import OwfCommit.Arguments.GraphAccess.Marked
import OwfCommit.Arguments.GraphAccess.Cycle

/-! Check the cycle response by reconstructing and comparing its canonical serialization before accepting. -/
namespace OwfCommit.GraphAccessCircle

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
open GraphAccessCycle (flags liftWord)
open GraphWire (encode checkWire decode)
open private OwfCommit.GraphWire.encodeMarked OwfCommit.GraphWire.edgeVector
  OwfCommit.GraphWire.cycleEntries from OwfCommit.Arguments.Graph.GraphWire

theorem cycle_equation {k : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph k) (t : Commitments k)
    (m : Word) :
    checkWire P n G t true m =
    (decide (encode (.cycle (candidate k m)) = m) &&
     (validCycle (candidate k m).cycle && decide (∀ i : Fin (entries k),
       mark m i.val = true → P.verify n (t ((edgeOrder k).get i)) true (witness m i.val) = true))) := by
  have valid :
      (∀ e : ↥(candidate k m).cycle,
        P.verify n (t e.val) true ((candidate k m).witness e) = true) ↔
      (∀ i : Fin (entries k), mark m i.val = true →
        P.verify n (t ((edgeOrder k).get i)) true (witness m i.val) = true) := by
    constructor
    · intro all i yes
      have member : (edgeOrder k).get i ∈ (candidate k m).cycle :=
        (mark_mem m _).mpr (by rw [pos_edge]; exact yes)
      simpa only [candidate,pos_edge] using all ⟨(edgeOrder k).get i,member⟩
    · intro all e
      simpa only [edge_pos,candidate] using all (pos e.val) ((mark_mem m e.val).mp e.property)
  rw [checkWire]
  by_cases good : encode (.cycle (candidate k m)) = m
  · have ok := GraphWire.decode_eq_some_iff.mpr good.symm
    rw [ok,check,checkCycle,decide_eq_true good,Bool.true_and]
    exact congrArg (fun z => validCycle (candidate k m).cycle && z) (decide_eq_decide.mpr valid)
  · rw [decide_eq_false good,Bool.false_and]
    cases h : decode k m with
    | none => rfl
    | some a =>
      cases a with
      | full => rfl
      | cycle a =>
        have eq := GraphWire.decode_eq_some_iff.mp h
        rw [eq,candidate_encoded] at good
        exact False.elim (good rfl)

variable {X : Type} {r n h : X → ℕ} {u m : X → Word}

theorem data (input : Fits r u) (H : Computes r u (digits h)) (M : Computes r u m) :
    Computes r u (fun x => flags (candidate (h x) (m x)).cycle) ∧
    Computes r u (fun x => encode (.cycle (candidate (h x) (m x)))) := by
  have K := count input H
  have D := room input K
  obtain ⟨Y,Z⟩ := readSlot D (liftWord input K M) (GateArithmeticTable.index input K)
  constructor
  · apply (bits (g := fun x i => mark (m x) i.val) input K Y).output
    intro x
    unfold flags
    apply congrArg List.ofFn
    funext i
    simp only [mark_mem,pos_edge]
    simp
  · have S := byBit D Y (cat D (literal D [true]) (wrap D Z)) (literal D [false])
    have T := table (f := fun x i => if mark (m x) i.val then true :: GraphWire.frame (witness (m x) i.val)
      else [false]) input K S
    apply (cat input (literal input [true]) T).output
    intro x
    rw [encode,VerifierQueryBinary.vector_eq]
    simp only [encoded_slot,List.cons_append,List.nil_append]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {t : ∀ x, Commitments (h x)}

local notation "P" => PublicTheorem.protocol I.wire f

theorem circle (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (G : ∀ x, Graph (h x))
    (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (T : Traces r u t) (M : Computes r u m) :
    Bit r u (fun x => checkWire P (n x) (G x) (t x) true (m x)) := by
  obtain ⟨Y,Z⟩ := data input H M
  have connected := GraphAccessCycle.cycle (C := fun x => (candidate (h x) (m x)).cycle) input H Y
  let k := fun x => entries (h x)
  let p := fun i : Range k => i.1
  have K := count input H
  have D := room input K
  have J := GateArithmeticTable.index input K
  have history := traceAt (t := fun i => t (p i)) (i := fun i => i.2) D (liftWord input K T) J
  obtain ⟨B,U⟩ := readSlot D (liftWord input K M) J
  have ok := HonestImplementationStop.verify hf C W D (lift input K N) history U (HonestImplementationCases.yes D)
  have checked := allFin (p := fun x (i : Fin (k x)) => mark (m x) i.val = true →
      (P).verify (n x) (t x ((edgeOrder _).get i)) true (witness (m x) i.val) = true) input K (by
    apply (byBit D B ok (literal D [true])).output
    intro i
    cases e : mark (m i.1) i.2.val <;> simp [e,p])
  apply (both input (WordAlgorithmEqual.words input Z M) (both input connected checked)).output
  intro x
  exact congrArg (fun z => [z]) (cycle_equation P (n x) (G x) (t x) (m x)).symm

end OwfCommit.GraphAccessCircle
