import V19FreshProofResources
import V19FreshProofPublic

/-! A computable input bound for the terminal controller, and a single
measured-word budget large enough for the terminal call, all exchanges,
and all independently sampled receiver blocks. -/
namespace OwfCommit.V19FreshProofBudget

open V19PublicKey (Index)
open V19StackProofCode V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofMul V19RoutineProofSub
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open V19UniformSender (Program width)
open V19FreshProofBound (cap cap_poly)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n L k : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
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
      ∀ x, V19FreshProofDraw.Fits I f (n x) (i x) (h x) (b x) := by
  obtain ⟨a,g,_⟩ := V19SendProofUniform.sizes A input N
  obtain ⟨key,row,_⟩ := V19HashProofEval.widths C input N
  have cal := V19HonestProofPrograms.build f C W input N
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
    · unfold V19FreshProofDraw.tree
      exact (Nat.sub_le _ _).trans (by omega)
    · unfold V19FreshProofDraw.rows
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by omega)

end
end OwfCommit.V19FreshProofBudget
