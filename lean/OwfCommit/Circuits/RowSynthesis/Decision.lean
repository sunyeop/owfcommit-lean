import OwfCommit.Circuits.RowSynthesis.Moments

/-! The rewind phase is just a majority vote. The successful Record
amplitude is a bounded correction, rounded down on an integer grid. -/
namespace OwfCommit.RowSynthesisDecision

open RowSynthesisMoments
noncomputable section
set_option maxHeartbeats 500000

variable {n m : ℕ} {a x y : ℝ}

def majority (h : Bits n) : ℝ := if n ≤ 2 * zeros h then 1 else -1

theorem majority_error (hn : 0 < n) (hx : x ∈ Set.Icc (-1) 1)
    (s : ℝ) (hs : s = 1 ∧ 0 < x ∨ s = -1 ∧ x < 0) :
    |response (@majority n) x - s| * x^2 ≤ 2 * (n : ℝ)⁻¹ := by
  have point (h : Bits n) : |majority h - s| * x^2 ≤ 2 * (average h - x)^2 := by
    unfold majority
    split
    next yes =>
      have hp : (n : ℝ) ≤ 2 * zeros h := by exact_mod_cast yes
      have nz : 0 ≤ average h := div_nonneg (sub_nonneg.mpr hp) (by positivity)
      rcases hs with ⟨rfl,_⟩ | ⟨rfl,neg⟩
      · simp; positivity
      · norm_num
        nlinarith [mul_nonpos_of_nonneg_of_nonpos nz neg.le]
    next no =>
      have hp : 2 * (zeros h : ℝ) < n := by exact_mod_cast Nat.lt_of_not_ge no
      have nz : average h ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hp.le) (by positivity)
      rcases hs with ⟨rfl,pos⟩ | ⟨rfl,_⟩
      · norm_num
        nlinarith [mul_nonpos_of_nonpos_of_nonneg nz pos.le]
      · simp; positivity
  rw [response_congr]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mse x hn) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  rw [abs_mul,abs_of_nonneg (weight_nonneg hx h),mul_assoc,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (point h) (weight_nonneg hx h)

/-- The positive magnitude of the correction. The sign is supplied by
the mark after the Fourier result has been computed. -/
def corr (a x : ℝ) : ℝ := a / (1 + Real.sqrt (1 + a*x))

theorem corr_bounds (ha : 0 ≤ a) (hu : a ≤ 1) (x : ℝ) :
    0 ≤ corr a x ∧ corr a x ≤ 1 := by
  unfold corr
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Real.sqrt_nonneg (1+a*x)])⟩

theorem corr_difference (ha : 0 ≤ a) (hu : a ≤ 1)
    (hx : -1 ≤ x) (hy : -1 ≤ y) :
    (1-a)*(corr a y - corr a x)^2 ≤ (y-x)^2 := by
  let u := Real.sqrt (1+a*x)
  let v := Real.sqrt (1+a*y)
  have h : 1-a ≤ 1+a*x := by nlinarith
  have k : 1-a ≤ 1+a*y := by nlinarith
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have u2 : u^2 = 1+a*x := Real.sq_sqrt (by linarith)
  have v2 : v^2 = 1+a*y := Real.sq_sqrt (by linarith)
  have diff : corr a y - corr a x = (u-v) * (corr a y / (1+u)) := by
    change a/(1+v) - a/(1+u) = (u-v) * (a/(1+v)/(1+u))
    field_simp
    ring
  have z : corr a y / (1+u) ∈ Set.Icc 0 1 := by
    obtain ⟨lo,hi⟩ := corr_bounds ha hu y
    exact ⟨div_nonneg lo (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  have le : (corr a y - corr a x)^2 ≤ (u-v)^2 := by
    rw [diff,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ z.1 z.2)
  have f : (u+v)*(u-v) = -(a*(y-x)) := by nlinarith
  calc
    _ ≤ (u+v)^2*(u-v)^2 := mul_le_mul (by nlinarith) le (sq_nonneg _) (sq_nonneg _)
    _ = a^2*(y-x)^2 := by rw [← mul_pow,f,neg_sq,mul_pow]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha hu)

def level (a : ℝ) (m : ℕ) (h : Bits n) := ⌊m * corr a (average h)⌋₊

def rounded (a : ℝ) (m : ℕ) (h : Bits n) : ℝ := -((level a m h : ℝ) / m)

theorem level_le (ha : 0 ≤ a) (hu : a ≤ 1) (m : ℕ) (h : Bits n) :
    level a m h ≤ m := by
  obtain ⟨lo,hi⟩ := corr_bounds ha hu (average h)
  exact Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) hi)

theorem round_error (ha : 0 ≤ a) (hu : a ≤ 1) (hm : 0 < m) (h : Bits n) :
    |rounded a m h + corr a (average h)| ≤ (m : ℝ)⁻¹ := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  let c := corr a (average h)
  have lo : 0 ≤ c := (corr_bounds ha hu _).1
  have a₁ : (level a m h : ℝ) ≤ m*c := Nat.floor_le (by positivity)
  have a₂ : m*c < (level a m h : ℝ) + 1 := Nat.lt_floor_add_one _
  change |(-((level a m h : ℝ)/m)) + c| ≤ _
  rw [abs_of_nonneg]
  · field_simp
    linarith
  · field_simp
    linarith

theorem correction_error (ha : 0 ≤ a) (hu : a ≤ 1)
    (hn : 0 < n) (hm : 0 < m) (hx : x ∈ Set.Icc (-1) 1) :
    (1-a) * (response (@rounded n a m) x - (-corr a x))^2 ≤
      2 * (m : ℝ)⁻¹^2 + 2 * (n : ℝ)⁻¹ := by
  have point (h : Bits n) :
      (1-a) * (rounded a m h - (-corr a x))^2 ≤
        2 * (m : ℝ)⁻¹^2 + 2 * (average h-x)^2 := by
    have e := sq_le_sq.mpr ((round_error ha hu hm h).trans (le_abs_self _))
    have f := corr_difference ha hu hx.1 (average_mem hn h).1
    have g := mul_le_of_le_one_left (sq_nonneg (rounded a m h + corr a (average h)))
      (show 1-a ≤ 1 by linarith)
    have r := mul_nonneg (show 0 ≤ 1-a by linarith)
      (sq_nonneg ((rounded a m h + corr a (average h)) + (corr a (average h)-corr a x)))
    linarith only [e,f,g,r]
  have p := Finset.sum_le_sum (s := (Finset.univ : Finset (Bits n))) fun h _ =>
    mul_le_mul_of_nonneg_left (point h) (weight_nonneg hx h)
  simp only [mul_add,mul_left_comm (weight x n _) (1-a),mul_left_comm (weight x n _) 2,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,weight_sum,one_mul] at p
  refine le_trans (mul_le_mul_of_nonneg_left (response_sq hx _ _) (sub_nonneg.mpr hu)) ?_
  refine p.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mse x hn) (by norm_num))

end
end OwfCommit.RowSynthesisDecision
