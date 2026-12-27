import OwfCommit.Arguments.GraphAccess.Circle
import OwfCommit.Recording.RecordedConflict

/-! Decode selected cycle labels including the empty fallback on malformed responses. -/
namespace OwfCommit.GraphAccessCycleLabel

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (skip scan wrap field prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data)
open HonestImplementationCases (Bit byTest)
open HonestImplementationBits (both len neg)
open VerifierQueryBinary (count)
open VerifierQueryEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open GraphAccessBasic GraphAccessMarked
open RecordedConflict (cycleFromWire)
open GraphWire (decode encode)
open private OwfCommit.RecordedConflict.rejectedCycle from OwfCommit.Recording.RecordedConflict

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
  have E := WordAlgorithmEqual.words input (GraphAccessCircle.data input H M).2 M
  obtain ⟨A,B⟩ := readSlot input M J
  have R := transfer (WordAlgorithmPredicate.and input E (HonestImplementationCases.flag A))
    (fun x => (selected (m x) (i x)).symm)
  refine ⟨R,?_⟩
  apply (iteWord input R B (literal input [])).output
  intro x
  by_cases ok : (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle
  · simp only [ok,ite_true,dite_true,witness_eq]
  · simp only [ok,ite_false,dite_false]

end OwfCommit.GraphAccessCycleLabel
