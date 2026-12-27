import OwfCommit.Arguments.Implementation.Query
import OwfCommit.Arguments.GraphAccess.Basic

/-! Read the original public transcript table from the serialized graph frame.
Rebuild the unary sequence representation with the selected edge updated. -/
namespace OwfCommit.TerminalCircuitFields

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields
open ArgumentImplementationQuery (Saved headWord Parts separate)
open NPStreamSource (Frame)
open OpeningLiveSend (encode)
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open GateArithmeticTable (room lift source extended)
open GraphAccessBasic (pos edge_pos pos_edge position Traces traceAt)
open HamiltonianProtocol MatrixGuess
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

open private OwfCommit.NPRowCodec.exchanges OwfCommit.NPRowCodec.exchanges_min_length
  OwfCommit.NPRowCodec.bitWord OwfCommit.NPRowCodec.bitVector_length from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram

variable {X : Type} {r n d h j : X → ℕ} {u v w : X → Word}
  {f : X → Saved} {t : X → Transcript}

theorem recordOf (input : Fits r u) (V : Computes r u (fun x => encodeTranscript (t x))) :
    History r u t := by
  obtain ⟨N,H⟩ := natural input V
  have cnt : Poly r (fun x => (t x).length) := (fits_of_computes H input).mono (fun x => by
    change (t x).length ≤ (OwfCommit.NPRowCodec.exchanges (t x)).length
    have := OwfCommit.NPRowCodec.exchanges_min_length (t x)
    omega)
  exact WordAlgorithmHistory.make input (number_of_repr input N cnt)
    (H.output (fun x => (VerifierQueryBinary.exchanges (t x)).symm))

theorem getRecord {l : X → List Transcript} {i : ∀ x, Fin (l x).length}
    (input : Fits r u)
    (V : Computes r u (fun x => (l x).flatMap encodeTranscript))
    (I : Computes r u (digits fun x => (i x).val)) :
    History r u (fun x => (l x).get (i x)) := by
  let first := fun x => (l x).take (i x).val
  let tail := fun x => ((l x).drop ((i x).val+1)).flatMap encodeTranscript
  have N : Computes r u (digits fun x => (first x).length) := numEq I (fun x => by
    simp only [first,List.length_take,min_eq_left (i x).isLt.le])
  have T : Computes r u (fun x => (first x).flatMap encodeTranscript ++
      (encodeTranscript ((l x).get (i x)) ++ tail x)) := by
    apply V.output
    intro x
    have eq := congrArg (fun a : List Transcript => a.flatMap encodeTranscript)
      (List.take_append_drop (i x).val (l x))
    rw [List.flatMap_append,List.drop_eq_getElem_cons (i x).isLt,List.flatMap_cons] at eq
    exact eq.symm
  exact recordOf input (transcript input (pastList input N T)).1

theorem recoverRows {g : ∀ x, Commitments (h x)} (input : Fits r u)
    (H : Computes r u (digits h))
    (V : Computes r u (fun x => encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector (g x)))) :
    Traces r u g := by
  let rows := fun x => List.ofFn (fun i => g x ((edgeOrder _).get i))
  have N : Computes r u (digits fun x => (rows x).length) :=
    numEq (VerifierQueryBinary.count input H) (fun _ => List.length_ofFn.symm)
  have A : Computes r u (fun x => (rows x).flatMap encodeTranscript) :=
    V.output (fun _ => list_eq _ _)
  apply WordAlgorithmSequence.build input N
  let m := fun x => (rows x).length
  exact getRecord (l := fun y : Range m => rows y.1) (i := fun y => y.2)
    (room input N) ((WordAlgorithmPair.tail (room input N)).seq (A.restrict (fun y : Range m => y.1))) (GateArithmeticTable.index input N)

theorem updateRows {g : ∀ x, Commitments (h x)} {e : ∀ x, Edge (h x)}
    (input : Fits r u) (H : Computes r u (digits h)) (G : Traces r u g)
    (J : Computes r u (digits fun x => (pos (e x)).val)) (T : History r u t) :
    Traces r u (fun x => Function.update (g x) (e x) (t x)) := by
  have N := VerifierQueryBinary.count input H
  apply WordAlgorithmData.vector (e := fun _ => record)
    (b := fun x i => Function.update (g x) (e x) (t x) ((edgeOrder _).get i)) input N
  let m := fun x => entries (h x)
  let p := fun i : Range m => i.1
  have B := room input N
  have I := GateArithmeticTable.index input N
  have L := traceAt (t := fun i : Range m => g (p i)) (i := fun i => i.2)
    B ((WordAlgorithmPair.tail B).seq (G.restrict p)) I
  have E := natEq B I (lift input N J)
  apply (iteWord B E ((WordAlgorithmPair.tail B).seq (T.restrict p)) L).output
  intro i
  have eq : i.2.val = (pos (e i.1)).val ↔ (edgeOrder _).get i.2 = e i.1 := by
    rw [← Fin.ext_iff,← (ProtocolCost.edgeOrder_nodup _).get_inj_iff,edge_pos]
  by_cases hi : i.2.val = (pos (e i.1)).val
  · simp only [ite_eq_left hi,eq.mp hi,Function.update_self]
    rfl
  · simp only [ite_eq_right hi,Function.update_of_ne (mt eq.mpr hi)]
    rfl

end OwfCommit.TerminalCircuitFields
