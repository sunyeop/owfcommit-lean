import OwfCommit.Binding.CompilerHistories

/-!
# Survival probability across commitment copies

The announced digest and the list recorded before the coin toss determine which outcome stops
the run. The other outcome can still lead to an abort, so at most half the surviving
probability reaches the next copy.
-/
namespace OwfCommit.CompilerTarget

open SourceRepairCost
open scoped Classical ENNReal
noncomputable section

/-- A state records the announced digest and the pre-coin list. The run
reaches another copy only on the one coin value that misses the stopping
event. Its transition can still abort on that value. -/
structure CoinProcess where
  count : ℕ
  initial : PMF (Option (Fin count))
  digestListed : ℕ → Fin count → Bool
  next : ℕ → Fin count → Bool → PMF (Option (Fin count))

namespace CoinProcess
variable (D : CoinProcess)

def live (i : ℕ) (x y : Fin D.count) : ℝ :=
  (∑ b : Bool, if b = D.digestListed i x then 0 else ((D.next i x b) (some y)).toReal) / 2

def reached : ℕ → Fin D.count → ℝ
  | 0, y => (D.initial (some y)).toReal
  | i+1, y => ∑ x, reached i x * D.live i x y

def mass (i : ℕ) := ∑ x, D.reached i x

private theorem some_le {X : Type} [Fintype X] (μ : PMF (Option X)) :
    ∑ x, (μ (some x)).toReal ≤ 1 := by
  have h := μ.tsum_coe
  rw [tsum_fintype] at h
  have sum := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),Fintype.sum_option] at sum
  simp only [ENNReal.toReal_one] at sum
  linarith [ENNReal.toReal_nonneg (a := μ none)]

theorem live_nonneg (i : ℕ) (x y : Fin D.count) : 0 ≤ D.live i x y := by
  unfold live
  exact div_nonneg (Finset.sum_nonneg fun b _ => by split <;> first | exact le_rfl | exact ENNReal.toReal_nonneg) (by norm_num)

theorem reached_nonneg (i : ℕ) (x : Fin D.count) : 0 ≤ D.reached i x := by
  induction i generalizing x with
  | zero => exact ENNReal.toReal_nonneg
  | succ i ih => exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (D.live_nonneg i j x)

theorem start : D.mass 0 ≤ 1 := some_le D.initial

theorem fair (i : ℕ) : D.mass (i+1) ≤ D.mass i / 2 := by
  have row (x : Fin D.count) : ∑ y, D.live i x y ≤ 1 / 2 := by
    cases h : D.digestListed i x <;>
      simp only [live,Fintype.sum_bool,h,Bool.true_eq_false,Bool.false_eq_true,
        ite_false,ite_true,add_zero,zero_add,← Finset.sum_div] <;>
      exact div_le_div_of_nonneg_right (some_le _) (by norm_num)
  unfold mass
  simp only [reached]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (row x) (D.reached_nonneg i x)

end CoinProcess
end
end OwfCommit.CompilerTarget
