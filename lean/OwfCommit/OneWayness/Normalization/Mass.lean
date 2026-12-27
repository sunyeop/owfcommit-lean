import OwfCommit.OneWayness.Normalization.Sample
import OwfCommit.Arguments.Soundness.ChallengeSoundness

/-! Every point mass is negligible. The bound is uniform over arbitrary choices of the point at each length. -/
namespace OwfCommit.NormalizationMass

open UniformInverter (backend)
open FairTapeMachine (original)
open NormalizationSample (independent)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} (f : FunctionFamily d)

def mass (n : ℕ) (y : Bits (d n)) : ℝ≥0∞ :=
  ∑ x : Bits n, if f n x = y then PMF.uniformOfFintype (Bits n) x else 0

theorem collision (n : ℕ) :
    inversionProbability f (independent d) n =
      ∑ x : Bits n, PMF.uniformOfFintype (Bits n) x * mass f n (f n x) := by
  rw [inversionProbability,PMF.bind_apply,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [independent,PMF.map_bind,PMF.bind_apply,tsum_fintype,mass]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : f n t = f n x <;> simp [PMF.pure_map,PMF.pure_apply,h]

theorem square_le (n : ℕ) (y : Bits (d n)) :
    (mass f n y)^2 ≤ inversionProbability f (independent d) n := by
  rw [pow_two,collision]
  conv_lhs => lhs; unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : f n x = y
  · rw [ite_eq_left h,h]
  · rw [ite_eq_right h,zero_mul]
    exact zero_le

theorem small (hf : IsPostQuantumOWF (original backend d) f) (y : ∀ n, Bits (d n)) :
    Negligible (fun n => mass f n (y n)) := by
  obtain ⟨A,h⟩ := NormalizationSample.available hf.outputLength
  have negl : Negligible (inversionProbability f A.run) := hf.oneWay A
  rw [h] at negl
  apply ChallengeSoundness.negligible_of_square
  exact Asymptotics.SuperpolynomialDecay.trans_eventuallyLE (Filter.Eventually.of_forall fun _ => zero_le)
    (Asymptotics.superpolynomialDecay_zero _ _) negl (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun n => square_le f n (y n))

end

end OwfCommit.NormalizationMass
