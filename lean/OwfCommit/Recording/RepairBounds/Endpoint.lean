import OwfCommit.Recording.RepairBounds.Law

/-! Finite analytic bounds for the installed estimate and repair
instruments. The cutoff and disturbance charges are made before any
union bound over source slots. -/
namespace OwfCommit.RepairBoundEndpoint

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open RepairBoundPlanes RepairBoundGentle UniformEstimateRepair CMSZCompletion
open PublicRepairSchedule (η δ)
open EstimateConcentrationRestore (score_sum_state)
open RepairBoundSelection
open RepairBoundEvents RepairBoundObservation HeavySourceRepairLaw
open PublicRepairSchedule (failure)
open HeavySourceEstimate.FixedSeed SourceRepairCost
open SourceStopExecution.Recorder
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem average {X : Type} [Fintype X] (μ : PMF X) (f g : X → ℝ) (B : ℝ) (n : ℕ)
    (bound : ∀ x, f x ≤ B + (n:ℝ)*g x)
    (cost : ∑ x, (μ x).toReal * g x ≤ δ n) :
    ∑ x, (μ x).toReal * f x ≤ B + (n:ℝ)*δ n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (bound x) (show 0 ≤ (μ x).toReal from ENNReal.toReal_nonneg))
  apply h.trans
  have const : (∑ x, (μ x).toReal * B) = B := expectation_const _ _
  simp only [mul_add,Finset.sum_add_distrib,const]
  refine add_le_add le_rfl ?_
  rw [show ∑ x, (μ x).toReal * ((n:ℝ) * g x) = (n:ℝ) * ∑ x, (μ x).toReal * g x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)]
  exact mul_le_mul_of_nonneg_left cost (by positivity)

theorem charged (K : ℝ) {n : ℕ} (hn : 0 < n) :
    K * (δ n + η n) + η n + (n:ℝ)*δ n ≤ failure K n := by
  have a : 0 < (n:ℝ) := by exact_mod_cast hn
  have nonneg : 0 ≤ η n := inv_nonneg.mpr a.le
  have h : (n:ℝ)*δ n = η n := by
    rw [δ,pow_two,← mul_assoc,η,mul_inv_cancel₀ a.ne',one_mul]
  rw [h,PublicRepairSchedule.failure,δ,Real.sqrt_sq nonneg]
  linarith only [nonneg]

theorem repair (n : ℕ) : UniformEstimateActiveCMSZ.AnalyticRepair n := by
  intro d sites padded estimates seeds indices fingerprints Image A v c g hn _ live repeated installed ρ
  have cost (σ : State d) : score (repeatEffect A.estimate v (η n)) σ.density ≤ δ n := by
    rw [← RepairBoundLaw.terminal_score A v live]
    exact repeated σ
  have tail := repeated ρ
  rw [RepairBoundLaw.terminal A v live] at tail
  rw [RepairBoundLaw.repaired A v c g live installed]
  exact (average (Quantum.law A.estimate ρ) _ _ _ n
    (fun x => combined_bound A.estimate A.lookahead (A.read c g) v hn cost x
      (Quantum.posterior A.estimate ρ x)) tail).trans (charged _ hn)

theorem estimates : FiniteGateCompiler.Estimates :=
  ⟨EstimateConcentrationRepeat.repeated, fun n _ => repair n⟩

end
end OwfCommit.RepairBoundEndpoint
