import OwfCommit.Simulation.QueryCompiler.Binary
import OwfCommit.Machines.WordAlgorithms.Data

/-! The controller stores the transcript table by public edge index and
records the first rejected sender message together with that index. -/
namespace OwfCommit.VerifierQueryHistory

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit)
open NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery

def stopped (m : Option (ℕ × Message)) : Word :=
  OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped m

def traces {h : ℕ} (hist : History h) : List Transcript :=
  List.ofFn (fun i : Fin (entries h) => hist.commitments ((edgeOrder h).get i))

def encode {h : ℕ} (hist : History h) : Word :=
  GraphWire.frame (serial record (traces hist)) ++ stopped hist.stopped

abbrev Table {X : Type} (r : X → ℕ) (u : X → Word) {h : X → ℕ} (hist : ∀ x, History (h x)) :=
  Given r u (fun x => entries (h x))
    (fun x i => record ((hist x).commitments ((edgeOrder (h x)).get i)))

abbrev Stored {X : Type} (r : X → ℕ) (u : X → Word) {h : X → ℕ} (hist : ∀ x, History (h x)) :=
  Computes r u (fun x => encode (hist x))

variable {X : Type} {r h n : X → ℕ} {u m : X → Word} {hist : ∀ x, History (h x)}
    {i : ∀ x, Fin (entries (h x))} {t : X → Transcript}

theorem vectorGet {α : Type} {e : X → α → Word} {v : ∀ x, Fin (n x) → α}
    {j : ∀ x, Fin (n x)} (input : Fits r u)
    (V : Data r u e (fun x => List.ofFn (v x)))
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => e x (v x (j x))) := by
  let k := fun x => (⟨(j x).val,by simp⟩ : Fin (List.ofFn (v x)).length)
  apply (WordAlgorithmSequence.get (i := k) input V J).output
  intro x
  simp [k]

theorem readAt (input : Fits r u) (H : Stored r u hist)
    (I : Computes r u (digits fun x => (i x).val)) :
    WordAlgorithmHistory.History r u
      (fun x => (hist x).commitments ((edgeOrder (h x)).get (i x))) := by
  have T := (project (v := fun x => serial record (traces (hist x)))
    (w := fun x => stopped (hist x).stopped) input H).1
  exact vectorGet (e := fun _ => record)
    (v := fun x j => (hist x).commitments ((edgeOrder (h x)).get j)) (j := i) input T I

theorem read (input : Fits r u) (H : Stored r u hist) :
    Table r u hist ∧ Computes r u (fun x => stopped (hist x).stopped) := by
  obtain ⟨T,S⟩ := project (v := fun x => serial record (traces (hist x)))
    (w := fun x => stopped (hist x).stopped) input H
  have N : Computes r u (digits fun x => entries (h x)) :=
    numEq (WordAlgorithmSequence.count (e := fun _ => record)
      (l := fun x => traces (hist x)) input T) (fun _ => List.length_ofFn)
  let p := fun j : Range (fun x => entries (h x)) => j.1
  have D := room input N
  exact ⟨readAt (hist := fun j => hist (p j)) (i := fun j => j.2) D
    ((WordAlgorithmPair.tail D).seq (H.restrict p)) (GateArithmeticTable.index input N),S⟩

theorem reconstruct (input : Fits r u) (N : Computes r u (digits fun x => entries (h x)))
    (T : Table r u hist) (S : Computes r u (fun x => stopped (hist x).stopped)) :
    Stored r u hist := by
  have D := WordAlgorithmData.vector (e := fun _ => record)
    (b := fun x j => (hist x).commitments ((edgeOrder (h x)).get j)) input N T
  exact cat input (wrap input D) S

theorem start (input : Fits r u) (N : Computes r u (digits fun x => entries (h x))) :
    Stored r u (fun x => History.start (h x)) :=
  reconstruct input N (literal (room input N) [false]) (literal input [false])

theorem hasStopped (input : Fits r u) (H : Stored r u hist) :
    Bit r u (fun x => (hist x).stopped.isSome) := by
  apply (HonestImplementationPeek.at_head input (read input H).2).output
  intro x
  dsimp only
  cases (hist x).stopped <;> rfl

theorem updated {h : ℕ} (hist : History h) (i j : Fin (entries h)) (t : Transcript)
    (o : Option Message) :
    (hist.advance i (t,o)).commitments ((edgeOrder h).get j) =
      if j.val = i.val then t else hist.commitments ((edgeOrder h).get j) := by
  by_cases eq : j.val = i.val
  · obtain rfl := Fin.ext eq
    rw [ite_eq_left rfl,History.advance_commitment]
  · have ne : (edgeOrder h).get j ≠ (edgeOrder h).get i :=
      fun bad => eq (congrArg Fin.val ((ProtocolCost.edgeOrder_nodup _).get_inj_iff.mp bad))
    simp only [History.advance,Function.update_of_ne ne,ite_eq_right eq]

theorem advance {o : X → Option Message} (input : Fits r u) (H : Stored r u hist)
    (I : Computes r u (digits fun x => (i x).val)) (T : WordAlgorithmHistory.History r u t)
    (O : WordAlgorithmFind.Found r u (fun _ => id) o) :
    Stored r u (fun x => (hist x).advance (i x) (t x,o x)) := by
  obtain ⟨A,S⟩ := read input H
  have D := (project (v := fun x => serial record (traces (hist x)))
    (w := fun x => stopped (hist x).stopped) input H).1
  have N : Computes r u (digits fun x => entries (h x)) :=
    numEq (WordAlgorithmSequence.count (e := fun _ => record)
      (l := fun x => traces (hist x)) input D) (fun _ => List.length_ofFn)
  apply reconstruct input N
  · let p := fun j : Range (fun x => entries (h x)) => j.1
    have B := room input N
    have E := natEq B (GateArithmeticTable.index input N) (lift input N I)
    have L := (WordAlgorithmPair.tail B).seq (T.restrict p)
    apply (iteWord B E L A).output
    intro j
    dsimp only [p]
    rw [updated]
    split <;> rfl
  · have msg := drop input O (number input 1)
    have err := cat input (literal input [true])
      (cat input (VerifierQueryBinary.numberField input I) (wrap input msg))
    have new := byBit input (WordAlgorithmFind.present input O) err (literal input [false])
    apply (byBit input (hasStopped input H) S new).output
    intro x
    dsimp only [History.advance]
    cases (hist x).stopped <;> cases o x <;> rfl

theorem advanceOk (input : Fits r u) (H : Stored r u hist)
    (I : Computes r u (digits fun x => (i x).val)) (T : WordAlgorithmHistory.History r u t) :
    Stored r u (fun x => (hist x).advance (i x) (t x,none)) :=
  advance (i := i) input H I T (literal input [])

theorem advanceAbort (input : Fits r u) (H : Stored r u hist)
    (I : Computes r u (digits fun x => (i x).val)) (T : WordAlgorithmHistory.History r u t)
    (M : Computes r u m) :
    Stored r u (fun x => (hist x).advance (i x) (t x,some (m x))) :=
  advance (i := i) input H I T (cat input (literal input [true]) M)

end OwfCommit.VerifierQueryHistory
