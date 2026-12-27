import OwfCommit.Simulation.BranchWeights.Basic
import OwfCommit.Simulation.RoundSchedule.Schedule

/-! Specialization to the scheduled verifier. The measured branch identity
comes from the native schedule law, including on entangled inputs. -/
namespace OwfCommit.SimulationBranchNative

open ClassicalInteraction GuessCircuitCost KrausEquality
open AdaptiveVerifierProgram (Program)
open SimulationBranchSpec (Realization)
open RoundScheduleControl (slot steps loaded_fits)
open RoundSchedule (schedule)
open RejectedRoundCode (Ready Core)
open RejectedRoundColumns (actual Accurate Correct)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (A : Program) (D : BitProtocol) (J : Round)

/-- Every loaded call fits its history slot, independently of the path. -/
theorem fits (x : Bits (SimulatorCoinsBits.width D J.n J.h)) (hist : List (Bits (slot A J)))
    (V : SharedOpening.Word J.d J.d) (ok : (schedule A D J x).word hist = some V) :
    V.env ≤ slot A J := by
  obtain ⟨H,phase,loaded⟩ := RoundSchedule.source A D J x hist ok
  exact loaded_fits A _ loaded

variable {W : PhysicalWorkspace.Program J.d}

theorem reference (valid : W.Preserves) (R : Realization W (schedule A D J) (steps D J))
    {r : ℕ} (ρ : JointOperator J.d r) :
    referenceAction (matchedKraus (W.circuit valid)) ρ = (actual A D J).branch true ρ :=
  (SimulationBranch.reference valid R ρ).trans (RoundSchedule.matched A D J ρ).symm

theorem accurate (valid : W.Preserves) (R : Realization W (schedule A D J) (steps D J)) :
    Accurate (actual A D J) W valid ((1/2 : ℝ)^J.n) :=
  SimulationBranch.accurate _ valid R (by positivity) (RoundSchedule.matched A D J)

theorem correct (C : Core A) (R : ∀ x : Ready A,
    Realization (C.output x) (schedule A D x.val) (steps D x.val)) :
    Correct D C :=
  fun x => accurate A D x.val (C.valid x) (R x)

end
end OwfCommit.SimulationBranchNative
