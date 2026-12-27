import OwfCommit.Recording.RootCircuit.Resources
import OwfCommit.Recording.RootCircuit.Public

/-! A computable input bound for the terminal controller, and a single
measured-word budget large enough for the terminal call, all exchanges,
and all independently sampled receiver blocks. -/
namespace OwfCommit.RootCircuitBudget

open PublicHashKey (Index)
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmMul WordAlgorithmSub
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open SenderMachine (Program width)
open RootCircuitBound (cap cap_poly)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n L k : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  (C : Code I) (W : WidthCode d) (A : Program)

include C W in
theorem places (input : Fits r u) (R : Computes r u (digits r))
    (N : Computes r u (digits n)) (short : Poly r L) :
    ∃ B : X → ℕ, Computes r u (digits B) ∧ ∀ x, cap I f A (n x) (L x) ≤ B x := by
  obtain ⟨c,e,bound⟩ := cap_poly (f := f) C W A input N short
  exact ⟨_,times input (number input c) (power input (plus input R (number input 1)) e),bound⟩

include C W in
theorem budget (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) :
    ∃ b : X → ℕ, Computes r u (digits b) ∧ (∀ x, k x ≤ b x) ∧
      (∀ x, width A (n x) ≤ b x) ∧ (∀ x, A.gates.fuel (n x) ≤ b x) ∧
      (∀ x, F.width (n x)+1 ≤ b x) ∧
      ∀ x, RootCircuitDraw.Fits I f (n x) (i x) (h x) (b x) := by
  obtain ⟨a,g,_⟩ := SenderCircuitUniform.sizes A input N
  obtain ⟨key,row,_⟩ := IndexedHashCircuitEval.widths C input N
  have cal := HonestImplementationPrograms.build f C W input N
  have B := plus input (plus input (plus input K a) g) (plus input
    (plus input (plus input key row) (number input 1))
    (plus input cal.receiver (times input cal.count cal.recvWidth)))
  refine ⟨_,B,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · omega
  · omega
  · omega
  · omega
  · constructor
    · omega
    · unfold RootCircuitDraw.tree
      exact (Nat.sub_le _ _).trans (by omega)
    · unfold RootCircuitDraw.rows
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by omega)

end
end OwfCommit.RootCircuitBudget
