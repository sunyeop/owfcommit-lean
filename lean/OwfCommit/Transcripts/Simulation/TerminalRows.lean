import OwfCommit.Transcripts.Simulation.TerminalHistory
import OwfCommit.Transcripts.Encoding.Uniform
import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Simulation.QueryCompiler.Wire

/-!
# Uniform conversion of the table to self-delimiting event packets

Every loop counter is bounded by a polynomial in the byte string's bit
length. In particular the length of a transcript is bounded by its own
exchange data before converting that binary count to a unary counter.
-/
namespace OwfCommit.TranscriptBridge.Terminal.Code
open ClassicalInteraction TranscriptBuffer
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open WordAlgorithmSum (numEq)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (table)
open GateArithmeticTable (room lift index)
open ArgumentImplementationFields (natural transcript pastList list_eq)
open NPRowCodec (encodeTranscript)
open WordAlgorithmHistory (History make sizeOfTrace)
open WordAlgorithmTrace (body)
open RoundInputCodeBinary (number_of_repr)
open GraphWire (encodeVector)
open private OwfCommit.NPRowCodec.exchanges OwfCommit.NPRowCodec.exchanges_min_length
  from OwfCommit.Arguments.Provers.RowCodec
set_option maxHeartbeats 620000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n b : X → ℕ} {u w : X → Word} {t : X → Transcript}

theorem unpack (F : Fits r u) (V : Computes r u (fun x => encodeTranscript (t x))) :
    History r u t := by
  have count : Poly r (fun x => (t x).length) := (fits_of_computes V F).mono (by
    intro x
    change (t x).length ≤ (encodeTranscript (t x)).length
    rw [encodeTranscript,List.length_append]
    have := OwfCommit.NPRowCodec.exchanges_min_length (t x)
    omega)
  unfold encodeTranscript at V
  obtain ⟨K,T⟩ := natural F V
  exact make F (number_of_repr F K count)
    (T.output fun _ => (VerifierQueryBinary.exchanges _).symm)

private theorem split {α : Type} (l : List α) (i : Fin l.length)
    (e : α → Message) (z : Message) :
    l.flatMap e ++ z = (l.take i.val).flatMap e ++
      (e (l.get i) ++ ((l.drop (i.val+1)).flatMap e ++ z)) := by
  have h := List.take_append_drop i.val l
  have eq : l.flatMap e ++ z = ((l.take i.val ++ l.drop i.val).flatMap e ++ z) :=
    congrArg (fun t => t.flatMap e ++ z) h.symm
  rw [eq,List.flatMap_append,List.drop_eq_getElem_cons i.isLt,List.flatMap_cons]
  simp only [List.append_assoc,List.get_eq_getElem]

theorem fetch {l : X → List Transcript} {i : ∀ x, Fin (l x).length}
    (F : Fits r u)
    (V : Computes r u (fun x => (l x).flatMap encodeTranscript ++ w x))
    (I : Computes r u (digits fun x => (i x).val)) :
    History r u (fun x => (l x).get (i x)) := by
  let p := fun x => (l x).take (i x).val
  have count : Computes r u (digits fun x => (p x).length) :=
    numEq I fun x => by rw [show p x = (l x).take (i x).val from rfl,List.length_take,min_eq_left (i x).isLt.le]
  have fields := pastList (l := p) F count
    (V.output (fun x => split (l x) (i x) encodeTranscript (w x)))
  exact unpack F (transcript F fields).1

theorem vector {v : ∀ x, Fin (n x) → Transcript} {j : ∀ x, Fin (n x)}
    (F : Fits r u)
    (V : Computes r u (fun x => encodeVector encodeTranscript (v x) ++ w x))
    (I : Computes r u (digits fun x => (j x).val)) :
    History r u (fun x => v x (j x)) := by
  let i := fun x => (⟨(j x).val,by simp⟩ : Fin (List.ofFn (v x)).length)
  apply (fetch (l := fun x => List.ofFn (v x)) (i := i) F
    (V.output fun x => congrArg (· ++ w x) (list_eq encodeTranscript (v x))) I).output
  intro x
  simp [i]

private theorem row_eq (b : ℕ) (t : Transcript) :
    encode (exchanges b t) = (List.finRange t.length).flatMap fun i =>
      packet (.exchange b (t.get i).1 (some (t.get i).2)) := by
  have eq := congrArg (fun l => encode (exchanges b l)) (List.ofFn_get t).symm
  conv => lhs; rw [eq]
  simp only [List.ofFn_eq_map,encode,exchanges,List.flatMap_map]

theorem row (F : Fits r u) (B : Computes r u (digits b)) (T : History r u t) :
    Computes r u (fun x => encode (exchanges (b x) (t x))) := by
  let a := fun x (i : Fin (t x).length) =>
    Event.exchange (b x) ((t x).get i).1 (some ((t x).get i).2)
  have N := sizeOfTrace F T
  have G := room F N
  let p := fun i : Range (fun x => (t x).length) => i.1
  have traces := (WordAlgorithmPair.tail G).seq (T.restrict p)
  obtain ⟨L,R⟩ := WordAlgorithmHistory.read (t := fun i => t (p i)) (i := fun i => i.2)
    G traces (index F N)
  have data : TranscriptBuffer.Program.Ready _ _
      (fun i : Range (fun x => (t x).length) => fields (a i.1 i.2)) :=
    ⟨literal G [false,false,true],lift F N B,L,R⟩
  exact (table (f := fun x i => packet (a x i)) F N
    (data.encode G)).output (fun x => (row_eq _ _).symm)

theorem rows {v : ∀ x, Fin (n x) → Transcript} (F : Fits r u)
    (N : Computes r u (digits n))
    (V : Computes r u (fun x => encodeVector encodeTranscript (v x) ++ w x)) :
    Computes r u (fun x => encode
      ((List.finRange (n x)).flatMap (fun i => exchanges i.val (v x i)))) := by
  let p := fun i : Range n => i.1
  have G := room F N
  have I := index F N
  have T := vector (v := fun i => v (p i)) (j := fun i => i.2)
    G ((WordAlgorithmPair.tail G).seq (V.restrict p)) I
  apply (table (f := fun x i => encode (exchanges i.val (v x i))) F N (row G I T)).output
  intro x
  simp only [encode,List.flatMap_assoc]

end OwfCommit.TranscriptBridge.Terminal.Code
