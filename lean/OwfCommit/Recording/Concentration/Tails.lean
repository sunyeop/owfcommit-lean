import OwfCommit.Recording.Concentration.Coin
import OwfCommit.Extraction.SuccessBound.Mass

/-! A lower comparison on the restored sector suffices. The mass
outside that sector can change the tested probability by at most its
total weight. -/
namespace OwfCommit.EstimateConcentrationTails

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open EstimateConcentrationCoin
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X]

def tested (t : X → X → Prop) (w : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, if t x y then w x y else 0

theorem tested_compl (t : X → X → Prop) (w : X → X → ℝ) (norm : ∑ x, ∑ y, w x y = 1) :
    tested (fun x y => ¬ t x y) w = 1 - tested t w := by
  rw [← norm, tested, tested]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : t x y <;> simp [h]

theorem product_sum (p : X → ℝ) (norm : ∑ x, p x = 1) :
    ∑ x, ∑ y, p x * p y = 1 := by
  simp only [← Finset.mul_sum,norm,mul_one]

theorem union (p : X → ℝ) (pos : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1)
    (s : X → ℝ) (a e : ℝ) :
    tested (fun x y => 2*e < |s x - s y|) (fun x y => p x * p y) ≤
      2 * (∑ x, if e < |s x - a| then p x else 0) := by
  let tail (x : X) := if e < |s x - a| then p x else 0
  have pt (x : X) : 0 ≤ tail x := by unfold tail; split <;> first | exact pos _ | exact le_rfl
  calc
    _ ≤ ∑ x, ∑ y, (tail x * p y + p x * tail y) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      split
      next h =>
        have big : e < |s x-a| ∨ e < |s y-a| := by
          have t := abs_sub_le (s x) a (s y)
          rw [abs_sub_comm a (s y)] at t
          by_contra! low
          linarith
        rcases big with hx | hy
        · have eq : tail x = p x := ite_eq_left hx
          rw [eq]
          exact le_add_of_nonneg_right (mul_nonneg (pos x) (pt y))
        · have eq : tail y = p y := ite_eq_left hy
          rw [eq]
          exact le_add_of_nonneg_left (mul_nonneg (pt x) (pos y))
      next => exact add_nonneg (mul_nonneg (pt x) (pos y)) (mul_nonneg (pos x) (pt y))
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,norm,mul_one,← Finset.sum_mul,one_mul]
      rw [two_mul]

theorem comparison {I : Type} [Fintype I] (t : X → X → Prop)
    (w : X → X → ℝ) (norm : ∑ x, ∑ y, w x y = 1)
    (α : I → ℝ) (pos : ∀ i, 0 ≤ α i) (unit : ∑ i, α i = 1)
    (f : I → X → ℝ) (total : ∀ i, ∑ x, f i x = 1)
    {loss err : ℝ} (hl : 0 ≤ loss) (hu : loss ≤ 1) (he : 0 ≤ err)
    (lower : ∀ x y, (∑ i, (1-loss) * α i * (f i x * f i y)) ≤ w x y)
    (err_bound : ∀ i, tested t (fun x y => f i x * f i y) ≤ err) :
    tested t w ≤ err + loss := by
  have bound : (1-loss)*(1-err) ≤ tested (fun x y => ¬ t x y) w := by
    calc
      _ = ∑ i, (1-loss) * α i * (1-err) := by
        rw [← Finset.sum_mul,← Finset.mul_sum,unit,mul_one]
      _ ≤ ∑ i, (1-loss) * α i * tested (fun x y => ¬ t x y) (fun x y => f i x * f i y) := by
        apply Finset.sum_le_sum
        intro i _
        rw [tested_compl t _ (product_sum _ (total i))]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (err_bound i) _)
          (mul_nonneg (sub_nonneg.mpr hu) (pos i))
      _ ≤ _ := by
        simp only [tested, Finset.mul_sum,mul_ite,mul_zero]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro y _
        by_cases h : t x y <;> simp [h,lower]
  rw [tested_compl t w norm] at bound
  linarith only [bound,mul_nonneg hl he]

theorem fixed_bias {p e : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ e)
    {n : ℕ} (hn : 0 < n) :
    tested (fun x y => 2*e < |rate n true x - rate n true y|)
      (fun x y => weight p n true x * weight p n true y) ≤
        2 * (2 * Real.exp (-(2*n*e^2))) :=
  le_trans (union (weight p n true) (weight_pos hp hu n true) (weight_sum p n true)
    (rate n true) p e) (mul_le_mul_of_nonneg_left (concentration hp hu he hn true) (by norm_num))

end
end OwfCommit.EstimateConcentrationTails
