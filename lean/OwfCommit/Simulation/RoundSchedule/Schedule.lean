import OwfCommit.Simulation.RoundSchedule.Edges
import OwfCommit.Simulation.Randomness.Law

/-! Read one complete fair tape. Every non-idle step is a loaded query from
the original round. The accepting branch agrees with that of its fixed trial,
including its action on an arbitrary external register. -/
namespace OwfCommit.RoundSchedule

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open AdaptiveVerifierQuery (Phase Query)
open InputSizedVerifier (reclock)
open VerifierInputEndpoint (loaded observed)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad eval)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open RoundScheduleControl RoundScheduleCalls

open SimulatorCoinsBits (width guess perm tapes)

def draw (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h)) : Draw P J :=
  ⟨guess x,perm P J.n J.h x,tapes P J.n J.h x⟩

def schedule (A : Program) (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h)) :
    Plan J.d (slot A J) :=
  build A (draw P J x)

theorem source (A : Program) (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h))
    (hist : List (Bits (slot A J))) {W : SharedOpening.Word J.d J.d}
    (h : (schedule A P J x).word hist = some W) :
    ∃ (H : History J.h) (ph : Phase), loaded A (request J H ph) = some W :=
  RoundScheduleControl.source A (draw P J x) hist h

theorem trial (A : Program) (P : BitProtocol) (J : Round) (x : Bits (width P J.n J.h))
    {r : ℕ} (ρ : JointOperator J.d r) :
    (SimulatorCoinsLaw.trial A P J x).apply true ρ = eval (schedule A P J x) (steps P J) [] ρ :=
  RoundScheduleEdges.fixed A (draw P J x) ρ

theorem matched (A : Program) (P : BitProtocol) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (InputSizedVerifier.native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ =
      ((2 : ℝ) ^ width P J.n J.h)⁻¹ • ∑ x, eval (schedule A P J x) (steps P J) [] ρ := by
  rw [SimulatorCoinsLaw.native_apply]
  simp only [trial]

end
end OwfCommit.RoundSchedule
