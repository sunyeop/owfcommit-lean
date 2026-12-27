import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A common threshold for two binomial distributions

For seven trials with success probabilities `a` and `a + c` in `[0,1]` and `c ≥ 0`, some
threshold separates the cumulative probabilities by at least `min (2*c) (1/14)`. The proof
integrates a Bernstein polynomial of degree six.
-/
namespace OwfCommit.Overlap

open Polynomial Set MeasureTheory
open scoped Interval

private theorem eval_formula (m k : ℕ) (u : ℝ) :
    (bernsteinPolynomial ℝ m k).eval u =
      (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m-k) := by
  simp [bernsteinPolynomial]

private theorem ordinary_nonneg (m k : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    0 ≤ (bernsteinPolynomial ℝ m k).eval u := by
  rw [eval_formula]
  have := hu.1
  have := sub_nonneg.mpr hu.2
  positivity

private noncomputable def binLeft (j : Fin 7) (wide : Bool) : ℝ :=
  max 0 ((j.val : ℝ)/7 - if wide then 1/56 else 0)

private noncomputable def binRight (j : Fin 7) (wide : Bool) : ℝ :=
  min 1 (((j.val : ℝ)+1)/7 + if wide then 1/56 else 0)

private noncomputable def binMinimum (wide : Bool) : ℝ :=
  if wide then 15*25^2*31^4/56^6 else 34560/7^6

/-- On both the original and the enlarged bins, the claimed minimum admits
an exact polynomial certificate in nonnegative distances to the endpoints. -/
private theorem bin_lower (j : Fin 7) (wide : Bool) {t : ℝ}
    (hl : binLeft j wide ≤ t) (hr : t ≤ binRight j wide) :
    binMinimum wide ≤ (bernsteinPolynomial ℝ 6 j.val).eval t := by
  let l := binLeft j wide
  let r := binRight j wide
  have hlt : l < r := by
    fin_cases j <;> cases wide <;> norm_num [l, r, binLeft, binRight]
  have certificate (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ (Nat.choose 6 j.val : ℝ) * (l*u + r*v)^j.val *
        ((1-l)*u + (1-r)*v)^(6-j.val) - binMinimum wide * (u+v)^6 := by
    fin_cases j <;> cases wide <;>
      (conv_rhs => norm_num [l, r, binLeft, binRight, binMinimum, Nat.choose]; ring_nf) <;>
      positivity
  have h := certificate (r-t) (t-l) (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)
  have hx : l*(r-t) + r*(t-l) = (r-l)*t := by ring
  have hc : (1-l)*(r-t) + (1-r)*(t-l) = (r-l)*(1-t) := by ring
  have hs : (r-t)+(t-l) = r-l := by ring
  have hp : (r-l)^j.val * (r-l)^(6-j.val) = (r-l)^6 := by
    rw [← pow_add]; congr 1; omega
  rw [hx, hc, hs, mul_pow, mul_pow] at h
  rw [eval_formula]
  apply le_of_mul_le_mul_right _ (pow_pos (sub_pos.mpr hlt) 6)
  calc
    binMinimum wide * (r-l)^6 ≤ _ := sub_nonneg.mp h
    _ = _ := by rw [← hp]; ring

private theorem integral_lower (p : ℝ[X]) {a b L : ℝ} (hab : a ≤ b)
    (bound : ∀ t ∈ Icc a b, L ≤ p.eval t) :
    (b-a)*L ≤ ∫ t in a..b, p.eval t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const : Continuous (fun _ : ℝ => L)).intervalIntegrable _ _)
    (p.continuous.intervalIntegrable _ _) bound
  simpa using h

private theorem exists_modal_bin {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ j : Fin 7, (j.val : ℝ)/7 ≤ x ∧ x ≤ ((j.val : ℝ)+1)/7 := by
  by_cases h : 6 ≤ 7*x
  · refine ⟨6, ?_, ?_⟩ <;> norm_num <;> linarith [hx.2]
  · let k := ⌊7*x⌋₊
    have hl : (k : ℝ) ≤ 7*x := Nat.floor_le (by linarith [hx.1])
    have hr : 7*x < (k : ℝ)+1 := Nat.lt_floor_add_one _
    have hk : (k : ℝ) < 7 := by linarith
    exact ⟨⟨k, by exact_mod_cast hk⟩, by dsimp; linarith, by dsimp; linarith⟩

/-- The seven-way integral overlap doubles until it reaches δ = 1/14. -/
theorem seven_integral_overlap {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c ≤ 1) :
    ∃ j : Fin 7, min (2*c) (1/14) ≤
      7 * ∫ t in a..a+c, (bernsteinPolynomial ℝ 6 j.val).eval t := by
  let h := min c (1/28 : ℝ)
  let x := a+h/2
  have hh : 0 ≤ h := le_min hc (by norm_num)
  have hhc : h ≤ c := min_le_left ..
  have h28 : h ≤ 1/28 := min_le_right ..
  have hax : a ≤ x := by dsimp [x]; linarith
  have hxb : x ≤ a+h := by dsimp [x]; linarith
  obtain ⟨j, hl, hr⟩ := exists_modal_bin (x := x) ⟨by linarith, by linarith⟩
  refine ⟨j, ?_⟩
  let p := bernsteinPolynomial ℝ 6 j.val
  have strong (t : ℝ) (ht : t ∈ Icc a (a+h))
      (left : (j.val : ℝ)/7 ≤ t) (right : t ≤ ((j.val : ℝ)+1)/7) :
      7/24 ≤ p.eval t := by
    apply le_trans (b := binMinimum false) (by norm_num [binMinimum])
    apply bin_lower j false
    · simp only [binLeft, Bool.false_eq_true, ite_false, sub_zero, max_le_iff]
      exact ⟨ha.trans ht.1, left⟩
    · simp only [binRight, Bool.false_eq_true, ite_false, add_zero, le_min_iff]
      exact ⟨by linarith [ht.2], right⟩
  have weak (t : ℝ) (ht : t ∈ Icc a (a+h)) : 7/25 ≤ p.eval t := by
    apply le_trans (b := binMinimum true) (by norm_num [binMinimum])
    apply bin_lower j true
    · simp only [binLeft, ite_true, max_le_iff]
      dsimp [x] at hl
      exact ⟨ha.trans ht.1, by linarith [ht.1]⟩
    · simp only [binRight, ite_true, le_min_iff]
      dsimp [x] at hr
      exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (p.continuous.intervalIntegrable a x (μ := volume))
    (p.continuous.intervalIntegrable x (a+h) (μ := volume))
  have hlocal : 2*h ≤ 7 * ∫ t in a..a+h, p.eval t := by
    by_cases left : (j.val : ℝ)/7 ≤ a
    · have h₁ := integral_lower p hax (fun t ht => strong t ⟨ht.1, ht.2.trans hxb⟩
        (left.trans ht.1) (ht.2.trans hr))
      have h₂ := integral_lower p hxb (fun t ht => weak t ⟨hax.trans ht.1, ht.2⟩)
      dsimp only [x] at h₁ h₂ hadd
      linarith
    · have right : a+h ≤ ((j.val : ℝ)+1)/7 := by linarith
      have h₁ := integral_lower p hax (fun t ht => weak t ⟨ht.1, ht.2.trans hxb⟩)
      have h₂ := integral_lower p hxb (fun t ht => strong t ⟨hax.trans ht.1, ht.2⟩
        (hl.trans ht.1) (ht.2.trans right))
      dsimp only [x] at h₁ h₂ hadd
      linarith
  have hfull : (∫ t in a..a+h, p.eval t) ≤ ∫ t in a..a+c, p.eval t := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      _ (p.continuous.intervalIntegrable _ _)
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Filter.Eventually.of_forall fun t ht => ordinary_nonneg _ _
      ⟨ha.trans ht.1.le, ht.2.trans hac⟩
  have hmin : min (2*c) (1/14) = 2*h := by
    dsimp [h]
    rcases le_total c (1/28) with h' | h'
    · rw [min_eq_left h', min_eq_left (by linarith)]
    · rw [min_eq_right h', min_eq_right (by linarith)]; norm_num
  rw [hmin]
  change 2*h ≤ 7 * ∫ t in a..a+c, p.eval t
  linarith [hlocal, hfull]

/-- The binomial CDF as a polynomial in the success probability. -/
noncomputable def cdf (m j : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (j+1), bernsteinPolynomial ℝ m k

theorem cdf_seven_derivative (j : ℕ) :
    (cdf 7 j).derivative = -7 * bernsteinPolynomial ℝ 6 j := by
  induction j with
  | zero => simp [cdf, bernsteinPolynomial.derivative_zero]
  | succ j ih =>
    have h : cdf 7 (j+1) = cdf 7 j + bernsteinPolynomial ℝ 7 (j+1) :=
      Finset.sum_range_succ ..
    rw [h, Polynomial.derivative_add, ih, bernsteinPolynomial.derivative_succ]
    norm_num
    ring

/-- A single threshold achieves the claimed difference between the two binomial CDFs. -/
theorem seven_cdf_overlap {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c ≤ 1) :
    ∃ j : Fin 7, min (2*c) (1/14) ≤ (cdf 7 j.val).eval a - (cdf 7 j.val).eval (a+c) := by
  obtain ⟨j, hj⟩ := seven_integral_overlap ha hc hac
  refine ⟨j, hj.trans_eq ?_⟩
  let p := bernsteinPolynomial ℝ 6 j.val
  have hder (t : ℝ) : HasDerivAt (cdf 7 j.val).eval ((-7 : ℝ) * p.eval t) t := by
    simpa [cdf_seven_derivative, p] using (cdf 7 j.val).hasDerivAt t
  have hcont : Continuous (fun t : ℝ => (-7 : ℝ) * p.eval t) := continuous_const.mul p.continuous
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a (a+c)) => hder t) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  change 7 * (∫ t in a..a+c, p.eval t) = _
  linarith

end OwfCommit.Overlap
