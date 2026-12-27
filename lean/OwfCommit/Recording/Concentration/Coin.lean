import Mathlib.Probability.Moments.SubGaussian
import OwfCommit.Recording.HeavySources.SourceEstimate

/-! A finite concentration bound for the number of repeated alternating
outcomes. Only the match indicators are independent at fixed bias.
The raw history bits need not be independent. -/
namespace OwfCommit.EstimateConcentrationCoin

open MeasureTheory ProbabilityTheory HeavySourceEstimate
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 450000

/-- Hoeffding's lemma specialized to a centered Bernoulli variable. -/
theorem coin_mgf {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (s : ℝ) :
    p * Real.exp (s * (1-p)) + (1-p) * Real.exp (s * (0-p)) ≤ Real.exp (s^2/8) := by
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1-p) • Measure.dirac false
  have hc : 0 ≤ 1-p := sub_nonneg.mpr hu
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one,← ENNReal.ofReal_add hp hc,add_sub_cancel, ENNReal.ofReal_one]⟩
  have integrate (f : Bool → ℝ) : (∫ b, f b ∂μ) = p * f true + (1-p) * f false := by
    unfold μ
    rw [integral_add_measure,integral_smul_measure,integral_smul_measure,integral_dirac,
      integral_dirac,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal hc]
    · rfl
    · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  let X (b : Bool) : ℝ := (if b then 1 else 0)-p
  have hx : AEMeasurable X μ := (measurable_of_countable X).aemeasurable
  have hb : ∀ᵐ b ∂μ, X b ∈ Set.Icc (0-p) (1-p) :=
    Filter.Eventually.of_forall (fun b => by cases b <;> simp [X])
  have hz : (∫ b, X b ∂μ) = 0 := by rw [integrate]; simp only [X,↓reduceIte,Bool.false_eq_true]; ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hx hb hz).mgf_le s
  rw [mgf,integrate,show 1-p-(0-p) = 1 by ring] at h
  norm_num [X] at h ⊢
  exact h.trans_eq (by congr 1; ring)

def step (p : ℝ) (b c : Bool) := if b = c then p else 1-p

def weight (p : ℝ) : (n : ℕ) → Bool → Bits n → ℝ
  | 0, _, _ => 1
  | n+1, b, h => step p b (h 0) * weight p n (h 0) (Fin.tail h)

theorem sum_cons {n : ℕ} (f : Bits (n+1) → ℝ) :
    ∑ h, f h = ∑ c : Bool, ∑ h : Bits n, f (Fin.cons c h) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

theorem weight_pos {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) (b : Bool) (h : Bits n) :
    0 ≤ weight p n b h := by
  induction n generalizing b with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    apply mul_nonneg _ (ih _ _)
    unfold step
    split
    · exact hp
    · exact sub_nonneg.mpr hu

theorem weight_sum (p : ℝ) (n : ℕ) (b : Bool) : ∑ h, weight p n b h = 1 := by
  induction n generalizing b with
  | zero => simp [weight, Bits]
  | succ n ih =>
    rw [sum_cons]
    simp only [weight,Fin.cons_zero,Fin.tail_cons,← Finset.mul_sum,ih,mul_one,Fintype.sum_bool]
    cases b <;> simp [step]

def centered (p : ℝ) (n : ℕ) (b : Bool) (h : Bits n) : ℝ :=
  (repetitions n b h : ℝ) - n*p

theorem centered_cons (p : ℝ) (n : ℕ) (b c : Bool) (h : Bits n) :
    centered p (n+1) b (Fin.cons c h) =
      ((if b = c then 1 else 0)-p) + centered p n c h := by
  simp only [centered,repetitions,Alternating.countMatches,Fin.cons_zero,Fin.tail_cons]
  split <;> push_cast <;> ring

theorem history_mgf {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (s : ℝ) (n : ℕ) (b : Bool) :
    (∑ h, weight p n b h * Real.exp (s * centered p n b h)) ≤ Real.exp (n * (s^2/8)) := by
  induction n generalizing b with
  | zero => simp [weight,centered,repetitions,Alternating.countMatches,Bits]
  | succ n ih =>
    have coin : (∑ c : Bool, step p b c * Real.exp (s * ((if b=c then 1 else 0)-p))) ≤
        Real.exp (s^2/8) := by
      rw [Fintype.sum_bool]
      cases b <;> simpa [step,add_comm] using coin_mgf hp hu s
    rw [sum_cons,Nat.cast_succ, add_mul,one_mul,Real.exp_add,mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right coin (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c _
    have nonneg : 0 ≤ step p b c := by
      unfold step
      split <;> first | exact hp | exact sub_nonneg.mpr hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih c) (mul_nonneg nonneg (Real.exp_pos _).le))
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro h _
    rw [centered_cons,weight,Fin.cons_zero,Fin.tail_cons,mul_add,Real.exp_add]
    ring

def rate (n : ℕ) (b : Bool) (h : Bits n) : ℝ := (repetitions n b h : ℝ) / n

private theorem pointwise {x e w : ℝ} {n : ℕ} (he : 0 ≤ e) (hw : 0 ≤ w) :
    (if n * e < |x| then w else 0) ≤ Real.exp (-(4*e*(n*e))) *
        (w * Real.exp (4*e*x) + w * Real.exp (-(4*e)*x)) := by
  split
  next big =>
    have le : Real.exp (4*e*(n*e)) ≤ Real.exp (4*e*x) + Real.exp (-(4*e)*x) := by
      rcases lt_abs.mp big with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h.le (by positivity))) (Real.exp_pos _).le
      · rw [neg_mul,← mul_neg]
        exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h.le (by positivity)))
    rw [Real.exp_neg,← mul_add,le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_left le hw
  next => positivity

theorem concentration {p e : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ e)
    {n : ℕ} (hn : 0 < n) (b : Bool) :
    (∑ h, if e < |rate n b h - p| then weight p n b h else 0) ≤
      2 * Real.exp (-(2 * n * e^2)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have test (h : Bits n) : e < |rate n b h-p| ↔ n*e < |centered p n b h| := by
    have eq : (n:ℝ) * |rate n b h-p| = |centered p n b h| := by
      rw [← abs_of_pos hn',← abs_mul,rate,mul_sub,mul_div_cancel₀ _ hn'.ne',centered]
    rw [← eq,mul_lt_mul_iff_right₀ hn']
  simp only [test]
  refine le_trans (Finset.sum_le_sum fun h _ =>
    pointwise (n := n) (x := centered p n b h) he (weight_pos hp hu n b h)) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (history_mgf hp hu (4*e) n b) (history_mgf hp hu (-(4*e)) n b))
    (Real.exp_pos _).le) ?_
  rw [neg_sq,← two_mul,mul_left_comm,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

end
end OwfCommit.EstimateConcentrationCoin
