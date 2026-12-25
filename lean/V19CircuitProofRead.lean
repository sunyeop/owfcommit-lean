import V19CircuitProofLayout
import V19ReversibleOWFReadout

/-! Uniform generation of the halt, length and data controls for a fixed-width XOR result. -/
namespace OwfCommit.V19CircuitProofRead

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FiniteGateSet V19PhaseProofBits
open V19GateStream (unary)
open V19CircuitProofPacket
open V19UniformWordMachine V19CircuitProofLogic
open V19ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open V19ReversibleTransducerLogic (Test)
open V19CircuitProofCoord V19CircuitProofTable
open V19CircuitProofLayout
open V19ReversibleOWFReadout (readout)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a n k t s d : X → ℕ} {u : X → Word}

theorem eachBit (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : Computes r u (digits t)) (S : Computes r u (digits s)) (i : ∀ x, Fin (k x))
    (I : Computes r u (digits fun x => (i x).val)) :
    Renders r u (fun x => column (a x) (t x) (s x) (readout P (n x) (k x) (i x))) := by
  have last := minus input K (number input 1)
  have pc := plus input A (number input (pcIndex P none))
  have prev := plus input A (location input N P (outputBank P) last false)
  have next := plus input A (location input N P (outputBank P) K false)
  have data := plus input A (location input N P (outputBank P) (minus input last I) true)
  have go := V19CircuitProofClause.read input T S pc prev next data
  apply (atMost input K N go (fixed input [])).output
  intro x
  by_cases h : k x ≤ n x
  · simp only [readout,dite_eq_left h,ite_eq_left h,column,List.flatMap_singleton]
    rfl
  · simp only [readout,dite_eq_right h,ite_eq_right h,column,List.flatMap_nil]

theorem finalLayer (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (D : Computes r u (digits d)) (S : Computes r u (digits s)) :
    Renders r u (fun x => layer (a x) (d x) (s x) (readout P (n x) (k x))) := by
  unfold layer
  apply V19CircuitProofTable.loop input K
  have h := room input K
  have pos := V19CircuitProofTable.index input K
  exact eachBit h P (lift input K A) (lift input K N) (lift input K K)
    (plus h (lift input K D) pos) (lift input K S) (fun i => i.2) pos

end OwfCommit.V19CircuitProofRead
