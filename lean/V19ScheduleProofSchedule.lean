import V19ScheduleProofEdges
import V19DrawProofLaw

/-! Read one complete fair tape. Every non-idle step is a loaded query from
the original round. The accepting branch agrees with that of its fixed trial,
including its action on an arbitrary external register. -/
namespace OwfCommit.V19ScheduleProofSchedule

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open V19AdaptivePath V19AdaptiveVerifierProgram V19AdaptiveVerifierTree
open V19AdaptiveVerifierQuery (Phase Query)
open V19InputSizedVerifier (reclock)
open V19DecodeProofEndpoint (loaded observed)
open V19FiniteGateSet (basis)
open V19ScheduleProofPlan (Plan pad eval)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open V19ScheduleProofControl V19ScheduleProofCalls

open V19DrawProofBits (width guess perm tapes)

def draw (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h)) : Draw P J :=
  ⟨guess x,perm P J.n J.h x,tapes P J.n J.h x⟩

def schedule (A : Program) (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h)) :
    Plan J.d (slot A J) :=
  build A (draw P J x)

theorem source (A : Program) (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h))
    (hist : List (Bits (slot A J))) {W : V19SharedOpening.Word J.d J.d}
    (h : (schedule A P J x).word hist = some W) :
    ∃ (H : History J.h) (ph : Phase), loaded A (request J H ph) = some W :=
  V19ScheduleProofControl.source A (draw P J x) hist h

theorem trial (A : Program) (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h))
    {r : ℕ} (ρ : JointOperator J.d r) :
    (V19DrawProofLaw.trial A P J x).apply true ρ = eval (schedule A P J x) (steps P J) [] ρ :=
  V19ScheduleProofEdges.fixed A (draw P J x) ρ

theorem matched (A : Program) (P : BitProtocol) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (V19InputSizedVerifier.native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ =
      ((2 : ℝ) ^ width P J.n J.h)⁻¹ • ∑ x, eval (schedule A P J x) (steps P J) [] ρ := by
  rw [V19DrawProofLaw.native_apply]
  simp only [trial]

end
end OwfCommit.V19ScheduleProofSchedule

