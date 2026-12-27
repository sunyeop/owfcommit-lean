import OwfCommit.Extraction.SuccessBound.Tail

/-! Finite scalar analysis of the ideal CHV common game. We use an explicit
cutoff and a fixed rational coin. The two-error term is bounded by a pair
of finite geometric sums. This section requires no asymptotic constants. -/
namespace OwfCommit.ExtractionBoundScale

open CHVDiscreteCut ExtractionBoundTail
open scoped Classical
noncomputable section

def params : Parameters := ⟨4096, by decide, 1/8, by norm_num, by norm_num⟩

def factor : ℝ := 1 / (2:ℝ)^17

def zeta (q : ℕ) : ℝ := Real.sqrt (2 * (1 - (params.coin : ℝ) / (q : ℝ)))

theorem zeta_ge (q : ℕ) (hq : 0 < q) : 5 / 4 ≤ zeta q := by
  have hp : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hcoin : (params.coin : ℝ) / (q : ℝ) ≤ 1 / 8 :=
    (div_le_self params.positive_real.le hp).trans (by norm_num [params])
  apply Real.le_sqrt (by norm_num) (by linarith) |>.mpr
  linarith

theorem zeta_square (q r : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    (2 : ℝ)^r / 2 ≤ (zeta q ^ r)^2 := by
  have hp : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  let η := (params.coin : ℝ) / (q : ℝ)
  have hn : η ≤ 1 / 8 := (div_le_self params.positive_real.le hp).trans (by norm_num [params])
  have he : 0 ≤ η := div_nonneg params.positive_real.le hqpos.le
  have hsmall : (r : ℝ) * η ≤ 1/8 := by
    calc
      _ ≤ (q : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) he
      _ = (params.coin : ℝ) := mul_div_cancel₀ _ hqpos.ne'
      _ = 1 / 8 := by norm_num [params]
  have hpow : (1 : ℝ)/2 ≤ (1 - η)^r := by
    have h := one_add_mul_le_pow (R := ℝ) (a := -η) (by linarith) r
    rw [← sub_eq_add_neg] at h
    linarith
  have hz : (zeta q)^2 = 2 * (1 - η) := Real.sq_sqrt (by linarith)
  rw [pow_right_comm, hz, mul_pow, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem geom (u : ℝ) (hu : 5 / 4 ≤ u) (r : ℕ) :
    ∑ i ∈ Finset.range r, u^i ≤ 4 * u^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have hp : 0 ≤ u := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg hp r)]

theorem double_geom (u : ℝ) (hu : 5 / 4 ≤ u) (r : ℕ) :
    (∑ j ∈ Finset.range r, ∑ i ∈ Finset.range j, u^i) ≤ 16 * u^r := by
  calc
    _ ≤ ∑ j ∈ Finset.range r, 4 * u^j := Finset.sum_le_sum fun j _ => geom u hu j
    _ = 4 * ∑ j ∈ Finset.range r, u^j := (Finset.mul_sum ..).symm
    _ ≤ 16 * u^r := by linarith [geom u hu r]

theorem tail_large (m n a : ℕ) (hc : 0 < (depth m n a params.cutoff).val) :
    4096 ≤ (2 : ℝ)^(tail m n a params.cutoff) * (inversePower n a / 2) := by
  have h : tail m n a params.cutoff < m := Nat.sub_pos_iff_lt.mp hc
  let T := 2 * params.cutoff * (n+1)^a
  have hT : tail m n a params.cutoff = Nat.clog 2 T := by
    change min m (Nat.clog 2 T) < m at h
    change min m (Nat.clog 2 T) = Nat.clog 2 T
    exact min_eq_right (by omega)
  have pos : 0 < inversePower n a / 2 := half_pos (PublicModelAsymptotic.inverse_pos n a)
  change (params.cutoff : ℝ) ≤ _
  rw [← div_le_iff₀ pos, CHVDiscreteCut.scale,hT]
  exact_mod_cast Nat.le_pow_clog Nat.one_lt_two T

theorem remainder {u ε : ℝ} {r t : ℕ} (hu : 5 / 4 ≤ u)
    (he : 0 < ε) (ht : 4096 ≤ (2:ℝ)^t * ε) :
    2 * Real.sqrt (1 / (2:ℝ)^t) * (∑ j ∈ Finset.range r, ∑ i ∈ Finset.range j, u^i) ≤
      u^r * Real.sqrt ε / 2 := by
  have h : 1 / (2:ℝ)^t ≤ ε / 4096 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_div he.le, show Real.sqrt 4096 = 64 by norm_num] at hh
  have hp : 0 < u := by linarith
  calc
    _ ≤ 2 * Real.sqrt (1 / (2:ℝ)^t) * (16 * u^r) :=
      mul_le_mul_of_nonneg_left (double_geom u hu r) (by positivity)
    _ ≤ 2 * (Real.sqrt ε / 64) * (16 * u^r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)
    _ = _ := by ring

def meanScore {r : ℕ} (p : Fin (r+1) → ℝ) : ℝ :=
  ∑ i, ((PMF.uniformOfFintype (Fin (r+1))) i).toReal * p i

theorem meanScore_nonneg {r : ℕ} (p : Fin (r+1) → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ meanScore p :=
  Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (hp i)

theorem strategy_sum {r q : ℕ} (p : Fin (r+1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : r+1 ≤ q) :
    (∑ i, Real.sqrt (p i))^2 ≤ (q : ℝ)^2 * meanScore p := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (r+1))))
    (f := fun i => Real.sqrt (p i))
  simp only [Finset.card_univ,Fintype.card_fin,Real.sq_sqrt (hp _)] at h
  have total : (∑ i, p i) = ((r+1 : ℕ) : ℝ) * meanScore p := by
    simp only [meanScore, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, ← mul_assoc]
    rw [mul_inv_cancel₀ (by positivity),one_mul]
  rw [total,← mul_assoc, ← sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hr : ((r+1 : ℕ) : ℝ) ≤ (q : ℝ)) 2) (meanScore_nonneg p hp))

/-- A uniform coefficient covers both the no-record and each one-record
contribution in the branch triangle inequality. -/
def Triangle {r : ℕ} (q t : ℕ) (h : ℝ) (p : Fin (r+1) → ℝ) : Prop :=
  zeta q ^ r * Real.sqrt h ≤
    Real.sqrt (2 * (2:ℝ)^q) * (∑ i, Real.sqrt (p i)) +
    2 * Real.sqrt (1 / (2:ℝ)^t) *
      (∑ j ∈ Finset.range r, ∑ i ∈ Finset.range j, zeta q ^ i)

theorem triangle_square {r q t : ℕ} {ε h : ℝ} {p : Fin (r+1) → ℝ}
    (hr : r+1 ≤ q) (he : 0 < ε) (hh : ε ≤ h)
    (ht : 4096 ≤ (2:ℝ)^t * ε)
    (hp : ∀ i, 0 ≤ p i) (tri : Triangle q t h p) :
    (2:ℝ)^r * ε ≤ 16 * (2:ℝ)^q * (q:ℝ)^2 * meanScore p := by
  have hq : 0 < q := by omega
  have hz := zeta_ge q hq
  have hz0 : 0 ≤ zeta q := by linarith
  have hleft : zeta q ^ r * Real.sqrt ε / 2 ≤
      Real.sqrt (2 * (2:ℝ)^q) * (∑ i, Real.sqrt (p i)) := by
    have hsm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (pow_nonneg hz0 r)
    have hrem := remainder (r := r) hz he ht
    unfold Triangle at tri
    linarith only [tri, hsm, hrem]
  have hsq := pow_le_pow_left₀ (by positivity) hleft 2
  rw [div_pow, mul_pow, Real.sq_sqrt he.le, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h1 := mul_le_mul_of_nonneg_right (zeta_square q r hq (by omega)) he.le
  have h2 := mul_le_mul_of_nonneg_left (strategy_sum p hp hr) (by positivity : 0 ≤ 2 * (2:ℝ)^q)
  linarith only [h1,hsq,h2]

/-- At a positive cut, the finite branch inequality yields the constant
`1 / 2^17` in the original success bound. -/
theorem positive_scale (k m n a : ℕ) (hk : 0 < k)
    (hc : 0 < (depth m n a params.cutoff).val)
    {h : ℝ} (hh : inversePower n a / 2 ≤ h)
    {p : Fin ((depth m n a params.cutoff).val+1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (tri : Triangle (k+m) (tail m n a params.cutoff) h p) :
    factor * ((inversePower n a / 2)^2 / ((2 : ℝ)^k * ((k+m : ℕ) : ℝ)^2)) ≤ meanScore p := by
  let r := (depth m n a params.cutoff).val
  let t := tail m n a params.cutoff
  let ε := inversePower n a / 2
  let q := ((k+m : ℕ) : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : t ≤ m := min_le_left _ _
  have split : k+m = k+t+r := by
    have hr : r = m - t := rfl
    omega
  have hrq : r+1 ≤ k+m := by omega
  have he : 0 < ε := half_pos (PublicModelAsymptotic.inverse_pos n a)
  have hu : (2:ℝ)^t * ε ≤ 8192 :=
    (tail_size m n a params.cutoff (by decide)).trans (by norm_num [params])
  have hl := triangle_square hrq he hh (tail_large m n a hc) hp tri
  have hmean := meanScore_nonneg p hp
  let M := (2:ℝ)^k * q^2 * meanScore p
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : ε ≤ 16 * M * (2:ℝ)^t := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^r)
    refine hl.trans_eq ?_
    rw [show (2:ℝ)^(k+m) = 2^k * 2^t * 2^r by rw [split,pow_add,pow_add]]
    change 16 * _ * q^2 * meanScore p = _
    unfold M
    ring
  have hfinal : ε^2 ≤ 16 * M * 8192 := by
    calc
      _ ≤ (16 * M * (2:ℝ)^t) * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right hs he.le
      _ ≤ 16 * M * 8192 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (by positivity)
  change 1 / (2:ℝ)^17 * (ε^2 / ((2:ℝ)^k * q^2)) ≤ _
  field_simp
  unfold M at hfinal
  linarith only [hfinal]

end
end OwfCommit.ExtractionBoundScale
