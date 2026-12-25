import V19QueryProofGraph
import V19HonestProofStop
import V19RoutineProofFold
import WireSoundness

/-! Read a graph bit or a transcript by its two endpoints in the upper triangle. -/
namespace OwfCommit.V19GuardProofBasic

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (skip scan wrap field prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit byTest)
open V19HonestProofBits (both len neg)
open V19QueryProofBinary (count)
open V19QueryProofEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r h : X → ℕ} {u : X → Word}

theorem allFin (input : Fits r u) (H : Computes r u (digits h))
    {p : ∀ x, Fin (h x) → Prop} [∀ x, DecidablePred (p x)]
    (P : Checks (source h r) (extended h u) (fun i => p i.1 i.2)) :
    Checks r u (fun x => ∀ i, p x i) := by
  apply (V19RoutineProofGather.every (b := fun x i => decide (p x i)) input H P).output
  intro x
  apply congrArg (fun z => [z])
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true]

theorem existsFin (input : Fits r u) (H : Computes r u (digits h))
    {p : ∀ x, Fin (h x) → Prop} [∀ x, DecidablePred (p x)]
    (P : Checks (source h r) (extended h u) (fun i => p i.1 i.2)) :
    Checks r u (fun x => ∃ i, p x i) := by
  apply transfer (V19RoutineProofPredicate.not input (allFin (p := fun x i => ¬p x i)
    input H (V19RoutineProofPredicate.not (room input H) P)))
  intro x
  simp

def pos {k : ℕ} (e : Edge k) : Fin (entries k) :=
  ⟨(edgeOrder k).idxOf e,List.idxOf_lt_length_of_mem (mem_edgeOrder e)⟩

@[simp] theorem edge_pos {k : ℕ} (e : Edge k) : (edgeOrder k).get (pos e) = e :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_edgeOrder e))

@[simp] theorem pos_edge {k : ℕ} (i : Fin (entries k)) : pos ((edgeOrder k).get i) = i :=
  (ProtocolCost.edgeOrder_nodup k).get_inj_iff.mp (edge_pos _)

theorem allEdges {k : ℕ} (p : Edge k → Prop) :
    (∀ i, p ((edgeOrder k).get i)) ↔ ∀ e, p e :=
  ⟨fun h e => by simpa only [edge_pos] using h (pos e),fun h i => h _⟩

variable {e : ∀ x, Edge (h x)}

theorem position (input : Fits r u) (H : Computes r u (digits h))
    (A : Computes r u (digits fun x => (e x).val.1.val))
    (B : Computes r u (digits fun x => (e x).val.2.val)) :
    Computes r u (digits fun x => (pos (e x)).val) := by
  let k := fun x => entries (h x)
  have K := count input H
  have D := room input K
  have I := V19CircuitProofTable.index input K
  obtain ⟨U,V⟩ := endpoints (i := fun i : Range k => i.2) D (lift input K H) I
  have E := V19RoutineProofPredicate.and D (natEq D U (lift input K A)) (natEq D V (lift input K B))
  have same : Checks (source k r) (extended k u) (fun i => i.2 = pos (e i.1)) := by
    apply transfer E
    intro i
    change (((edgeOrder _).get i.2).val.1.val = _ ∧ ((edgeOrder _).get i.2).val.2.val = _) ↔ _
    rw [← Fin.ext_iff,← Fin.ext_iff,← Prod.ext_iff,← Subtype.ext_iff,
        ← (ProtocolCost.edgeOrder_nodup (h i.1)).get_inj_iff,edge_pos]
  have S := V19RoutineProofSum.sum (f := fun x i => if i = pos (e x) then i.val else 0)
    input K ((iteWord D same I (number D 0)).output (by intros; dsimp only [digits]; split <;> rfl))
  exact numEq S (fun _ => by simp)

theorem graphRead {G : ∀ x, Graph (h x)} (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (fun i => G x ((edgeOrder _).get i))))
    (A : Computes r u (digits fun x => (e x).val.1.val))
    (B : Computes r u (digits fun x => (e x).val.2.val)) : Bit r u (fun x => G x (e x)) := by
  apply (readBit (v := fun x i => G x ((edgeOrder _).get i)) (i := fun x => pos (e x))
    input V (position (e := e) input H A B)).output
  intro x
  rw [edge_pos]

abbrev Traces (r : X → ℕ) (u : X → Word) {h : X → ℕ} (t : ∀ x, Commitments (h x)) :=
  Data r u (fun _ => record) (fun x => List.ofFn (fun i => t x ((edgeOrder _).get i)))

theorem traceAt {t : ∀ x, Commitments (h x)} {i : ∀ x, Fin (entries (h x))}
    (input : Fits r u) (T : Traces r u t) (J : Computes r u (digits fun x => (i x).val)) :
    V19RoutineProofHistory.History r u (fun x => t x ((edgeOrder _).get (i x))) :=
  V19QueryProofHistory.vectorGet (v := fun x j => t x ((edgeOrder _).get j)) (e := fun _ => record)
    (j := i) input T J

end OwfCommit.V19GuardProofBasic
