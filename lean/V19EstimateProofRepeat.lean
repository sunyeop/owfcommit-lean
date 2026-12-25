import V19EstimateProofLaw
import V19EstimateProofTails

/-! The public CMSZ repeat-estimation bound, proved on the original
dilation and the actual posterior of the first reported estimate. -/
namespace OwfCommit.V19EstimateProofRepeat

open Matrix ClassicalInteraction InteractiveHashing V19CHVSetupBound
open ProverInstruments V19HeavySourceEstimate V19PhysicalReadout V19BoundProofMass
open V19EstimateProofCoin V19EstimateProofTails V19EstimateProofSpectrum
open V19EstimateProofLaw V19EstimateProofDiscard V19HeavyInstalledEstimate
open SourceRootReadout SourceStopExecution V19PublicRepairSchedule
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (G : Dilation d) (t : ℕ) (ρ : State d)

theorem joint_lower (x y : Bits (2*(t+1))) :
    (∑ i, (1-(5/8:ℝ)^(t+1)) * score ((physical G).axis i) ρ.density *
      (weight (bias G i) (2*(t+1)) true x * weight (bias G i) (2*(t+1)) true y)) ≤
      joint (measured G t) ρ.density x y := by
  rw [joint,measured_trace]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl,hu⟩ := bias_bounds G i
  have pos := weight_pos (p := bias G i) (by linarith) (by linarith) (2*(t+1)) true y
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (measured_lower G t x i ρ.positive) pos)

theorem repeat_tail {ε : ℝ} (he : 0 ≤ ε) :
    eventProb (repeatLaw (estimator G t) ρ)
      (fun a => 2*ε < |rawValue t a.1 - rawValue t a.2|) ≤
      2 * (2 * Real.exp (-(2 * ((2*(t+1) : ℕ) : ℝ) * ε^2))) + (5/8:ℝ)^(t+1) := by
  rw [physical_event]
  have norm : ∑ i, score ((physical G).axis i) ρ.density = 1 := by
    rw [total_score,ρ.normalized,Complex.one_re]
  refine comparison (fun x y => 2*ε < |rate (2*(t+1)) true x - rate (2*(t+1)) true y|)
    (joint (measured G t) ρ.density) (joint_sum (measured G t) ρ)
    (fun i => score ((physical G).axis i) ρ.density)
    (fun i => score_pos ((physical G).pos i) ρ.positive) norm
    (fun i => weight (bias G i) (2*(t+1)) true)
    (fun i => weight_sum _ _ _) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
    (joint_lower G t ρ) ?_
  intro i
  obtain ⟨hl,hu⟩ := bias_bounds G i
  exact fixed_bias (p := bias G i) (by linarith) (by linarith) he (by positivity)

theorem repeated : V19FiniteGateCompiler.RepeatBound := by
  intro d G N _ ρ t
  have he : 0 ≤ η N / 4 := by unfold η; positivity
  have h := repeat_tail G t ρ he
  rw [show 2 * (η N / 4) = η N / 2 by ring,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

end
end OwfCommit.V19EstimateProofRepeat
