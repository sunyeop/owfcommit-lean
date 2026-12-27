import OwfCommit.Hashing.TargetReduction.Linear

/-! A one-sided exponential tail for finite independent samples, with an explicit polynomial number of repetitions. -/
namespace OwfCommit.TargetReductionConcentration

open TargetReductionMean TargetReductionLinear
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [Nonempty X]

theorem mgf {f : X → ℝ} {s b : ℝ} (small : 0 ≤ s) (room : s*b ≤ 1)
    (h : ∀ x, |f x| ≤ b) (zero : avg f = 0) :
    avg (fun x => Real.exp (s*f x)) ≤ Real.exp ((s*b)^2) := by
  have each (x : X) : Real.exp (s*f x) ≤ (s*b)^2 + 1 + s*f x := by
    have fit : |s*f x| ≤ s*b := by
      rw [abs_mul,abs_of_nonneg small]
      exact mul_le_mul_of_nonneg_left (h x) small
    have e := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (fit.trans room))).2
    have sq : (s*f x)^2 ≤ (s*b)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) fit _
    linarith
  apply (avg_mono each).trans
  rw [avg_add,avg_scale,avg_const,zero,mul_zero,add_zero]
  exact Real.add_one_le_exp _

theorem tail {f : X → ℝ} {s b : ℝ} (small : 0 ≤ s) (room : s*b ≤ 1)
    (h : ∀ x, |f x| ≤ b) (zero : avg f = 0) (T : ℕ) (a : ℝ) :
    avg (fun x : Fin T → X => mark (a ≤ ∑ i, f (x i))) ≤
      Real.exp (T*(s*b)^2 - s*a) := by
  have one (x : Fin T → X) : mark (a ≤ ∑ i, f (x i)) ≤
      (∏ i, Real.exp (s * f (x i))) / Real.exp (s*a) := by
    rw [← Real.exp_sum,← Finset.mul_sum]
    by_cases p : a ≤ ∑ i, f (x i)
    · rw [mark_yes p,one_le_div (Real.exp_pos _),Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left p small
    · rw [mark_no p]; positivity
  apply (avg_mono one).trans
  erw [avg_div,avg_pi (fun (_ : Fin T) (x : X) => Real.exp (s*f x)),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_sub,Real.exp_nat_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (avg_pos (fun _ => (Real.exp_pos _).le))
    (mgf small room h zero) T) (Real.exp_pos _).le

def copies (v n : ℕ) : ℕ := 65536*(v+1)^4*n

def margin (v n : ℕ) : ℝ := 512*((v:ℝ)+1)^3*n

theorem margin_le (v n : ℕ) : (n:ℝ) ≤ margin v n := by
  unfold margin
  apply le_mul_of_one_le_left (by positivity)
  have h : 1 ≤ ((v:ℝ)+1)^3 := one_le_pow₀ (by simp)
  linarith

theorem small_tail {f : X → ℝ} (v n : ℕ) (h : ∀ x, |f x| ≤ (v:ℝ)+1) (zero : avg f = 0) :
    avg (fun x : Fin (copies v n) → X => mark (margin v n ≤ ∑ i, f (x i))) ≤ rate n := by
  let u := (v:ℝ)+1
  let s := 1/(256*u^3)
  have hu : 1 ≤ u := by simp [u]
  have up : 0 < u := zero_lt_one.trans_le hu
  have sp : 0 ≤ s := by unfold s; positivity
  have room : s*u ≤ 1 := by
    dsimp [s]
    field_simp
    nlinarith
  apply (tail sp room h zero (copies v n) (margin v n)).trans
  have eq : (copies v n : ℝ)*(s*u)^2 - s*margin v n = -(n:ℝ) := by
    simp only [copies,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,margin]
    change 65536*u^4*n*(s*u)^2 - s*(512*u^3*n) = _
    dsimp [s]
    field_simp
    ring
  rw [eq,Real.exp_neg,rate,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) e n

end
end OwfCommit.TargetReductionConcentration
