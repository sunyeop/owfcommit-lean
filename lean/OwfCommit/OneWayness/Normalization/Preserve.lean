import OwfCommit.OneWayness.Normalization.Mass
import OwfCommit.OneWayness.Normalization.Compose

/-! Security of an output refinement that can be computed from the original image outside one exceptional value at each length. -/
namespace OwfCommit.NormalizationPreserve

open UniformInverter (backend)
open FairTapeMachine (Code original)
open NormalizationMass (mass small)
open NormalizationInput (Uniform Transform)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ → ℕ} (f : FunctionFamily d) (g : FunctionFamily e)

def check {d : ℕ → ℕ} (f : FunctionFamily d) (n : ℕ) (x : Bits n) :
    Option (Bits n) → Bool
  | none => false
  | some y => decide (f n y = f n x)

theorem test (refine : ∀ n x y, g n y = g n x → f n y = f n x)
    (n : ℕ) (x : Bits n) (μ : PMF (Option (Bits n))) :
    (μ.map (check g n x)) true ≤ (μ.map (check f n x)) true := by
  rw [PMF.map_apply,PMF.map_apply,tsum_fintype,tsum_fintype]
  apply Finset.sum_le_sum
  intro y _
  cases y with
  | none => simp [check]
  | some y =>
    by_cases h : g n y = g n x
    · simp [check,h,refine n x y h]
    · simp [check,h]

theorem compare (refine : ∀ n x y, g n y = g n x → f n y = f n x)
    (bad : ∀ n, Bits (d n)) (F : Transform d e)
    (agree : ∀ n x, f n x ≠ bad n → g n x = F n (f n x))
    (Q : InverterLaw e) (A : InverterLaw d) (run : ∀ n v, A n v = Q n (F n v)) (n : ℕ) :
    inversionProbability g Q n ≤ inversionProbability f A n + mass f n (bad n) := by
  simp only [inversionProbability,PMF.bind_apply,tsum_fintype,mass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : f n x = bad n
  · rw [ite_eq_left h]
    apply le_add_left
    exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  · rw [ite_eq_right h,add_zero,run,← agree n x h]
    exact mul_le_mul_of_nonneg_left (test f g refine n x _) zero_le

theorem secure (hf : IsPostQuantumOWF (original backend d) f)
    (refine : ∀ n x y, g n y = g n x → f n y = f n x)
    (bad : ∀ n, Bits (d n)) (F : Transform d e) (U : Uniform F)
    (agree : ∀ n x, f n x ≠ bad n → g n x = F n (f n x)) (Q : Code backend e) :
    Negligible (inversionProbability g Q.run) := by
  obtain ⟨A,run⟩ := NormalizationCompose.liftCode hf.outputLength U Q
  have s : Negligible (inversionProbability f A.run) := hf.oneWay A
  have h := s.add (small f hf bad)
  exact Asymptotics.SuperpolynomialDecay.trans_eventuallyLE (Filter.Eventually.of_forall fun _ => zero_le)
    (Asymptotics.superpolynomialDecay_zero _ _) h (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall (compare f g refine bad F agree Q.run A.run run))

end

end OwfCommit.NormalizationPreserve
