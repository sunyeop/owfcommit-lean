import V19GuardProofCircle
import RecordedConflict

/-! Decode selected cycle labels including the empty fallback on malformed responses. -/
namespace OwfCommit.V19GuardProofCycleLabel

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

open V19GuardProofBasic V19GuardProofMarked
open RecordedConflict (cycleFromWire)
open GraphWire (decode encode)
open private OwfCommit.RecordedConflict.rejectedCycle from RecordedConflict

theorem recovered {k : ℕ} {w : Word} {e : Edge k} (he : e ∈ (cycleFromWire k w).cycle) :
    encode (.cycle (candidate k w)) = w := by
  rw [cycleFromWire] at he
  cases h : decode k w with
  | none => simp [h,OwfCommit.RecordedConflict.rejectedCycle] at he
  | some a =>
    cases a with
    | full => simp [h,OwfCommit.RecordedConflict.rejectedCycle] at he
    | cycle a => rw [GraphWire.decode_eq_some_iff.mp h,candidate_encoded]

theorem cycle_match {k : ℕ} {w : Word} (ok : encode (.cycle (candidate k w)) = w) :
    cycleFromWire k w = candidate k w := by
  rw [cycleFromWire,GraphWire.decode_eq_some_iff.mpr ok.symm]

theorem selected {k : ℕ} (w : Word) (i : Fin (entries k)) :
    (edgeOrder k).get i ∈ (cycleFromWire k w).cycle ↔
    encode (.cycle (candidate k w)) = w ∧ mark w i.val = true := by
  constructor
  · intro he
    have ok := recovered he
    rw [cycle_match ok,mark_mem,pos_edge] at he
    exact ⟨ok,he⟩
  · rintro ⟨ok,yes⟩
    rw [cycle_match ok,mark_mem,pos_edge]
    exact yes

theorem witness_eq {k : ℕ} (w : Word) (i : Fin (entries k))
    (he : (edgeOrder k).get i ∈ (cycleFromWire k w).cycle) :
    (cycleFromWire k w).witness ⟨(edgeOrder k).get i,he⟩ = witness w i.val := by
  have ok := cycle_match (recovered he)
  generalize cycleFromWire k w = a at he ok ⊢
  subst a
  simp only [candidate,pos_edge]

variable {X : Type} {r h : X → ℕ} {u m : X → Word} {i : ∀ x, Fin (entries (h x))}

theorem edge (input : Fits r u) (H : Computes r u (digits h))
    (M : Computes r u m) (J : Computes r u (digits fun x => (i x).val)) :
    Checks r u (fun x => (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle) ∧
    Computes r u (fun x => if z : (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle
      then (cycleFromWire (h x) (m x)).witness ⟨(edgeOrder _).get (i x),z⟩ else []) := by
  have E := V19RoutineProofEqual.words input (V19GuardProofCircle.data input H M).2 M
  obtain ⟨A,B⟩ := readSlot input M J
  have R := transfer (V19RoutineProofPredicate.and input E (V19HonestProofCases.flag A))
    (fun x => (selected (m x) (i x)).symm)
  refine ⟨R,?_⟩
  apply (iteWord input R B (literal input [])).output
  intro x
  by_cases ok : (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle
  · simp only [ok,ite_true,dite_true,witness_eq]
  · simp only [ok,ite_false,dite_false]

end OwfCommit.V19GuardProofCycleLabel
