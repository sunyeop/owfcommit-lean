import OwfCommit.Hashing.TargetReduction.Bucket

/-! A single row of the straight-line reduction. The output of the response may depend on the whole matrix. Uniformly summing the pivot guesses avoids computing any fiber sizes. -/
namespace OwfCommit.TargetReductionCondition

open TargetReductionMean TargetReductionLinear TargetReductionBucket
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type} [DecidableEq I]

def exchange (i : I) : ((I → K) × K) ≃ ((I → K) × K) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem resample [Fintype I] [Fintype K] [Nonempty K] (i : I) (f : (I → K) → ℝ) :
    avg f = avg (fun k : I → K => avg (fun m => f (Function.update k i m))) := by
  have h := avg_equiv (exchange (K := K) i) (fun p => f p.1)
  rw [avg_pair,avg_pair (fun p => f p.1)] at h
  simpa only [avg_const,exchange,Equiv.coe_fn_mk] using h.symm

variable {v r : ℕ} (g : Bits v → Bits v) (x : Bits v)
    (z : MatrixKey v r → Bits v) (w : MatrixKey v r → ℝ)

def event (M : MatrixKey v r) : Prop :=
  hash g M x = hash g M (z M) ∧ Hard g r x (z M)

def reward (y : Bits v) (M : MatrixKey v r) := mark (g (z M) = y) * w M

theorem row_at (pos : ∀ M, 0 ≤ w M) (y : Bits v) :
    avg (fun M => mark (event g x z M) * reward g z w y M) ≤
      rate r * ∑ j, avg (fun M => reward g z w y (force j (g x) y M)) := by
  have nn (j : Fin v) : 0 ≤ avg (fun M => reward g z w y (force j (g x) y M)) :=
    avg_pos fun _ => mul_nonneg (mark_pos _) (pos _)
  by_cases same : g x = y
  · apply le_trans _ (mul_nonneg (rate_pos r).le (Finset.sum_nonneg fun j _ => nn j))
    apply avg_upper
    intro M
    by_cases h : event g x z M
    · have ne : g (z M) ≠ y := fun e => h.2.1 (same.trans e.symm)
      simp only [reward,mark_no ne,zero_mul,mul_zero,le_refl]
    · rw [mark_no h,zero_mul]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp same
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ j)) (rate_pos r).le)
  rw [← condition j hj (reward g z w y)]
  apply avg_mono
  intro M
  by_cases p : g (z M) = y
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mark_pos _) (pos M))
    apply mark_mono
    intro hit
    rw [← p]
    exact hit.1
  · simp [reward,mark_no p]

theorem row (pos : ∀ M, 0 ≤ w M) :
    avg (fun M => mark (event g x z M) * w M) ≤
      ∑ j, avg (fun u => avg (fun M => reward g z w (g u) (force j (g x) (g u) M))) := by
  apply le_of_mul_le_mul_left _ (rate_pos r)
  have h := avg_mono fun u => row_at g x z w pos (g u)
  rw [avg_scale,avg_sum,avg_comm] at h
  apply le_trans _ h
  rw [← avg_scale]
  apply avg_mono
  intro M
  simp only [reward,avg_scale,avg_mul]
  by_cases p : event g x z M
  · rw [mark_yes p,one_mul,one_mul]
    exact mul_le_mul_of_nonneg_right p.2.2 (pos M)
  · simp [mark_no p]

theorem rows {T : ℕ} (i : Fin T) (z : (Fin T → MatrixKey v r) → Bits v)
    (w : (Fin T → MatrixKey v r) → ℝ) (pos : ∀ M, 0 ≤ w M) :
    avg (fun M : Fin T → MatrixKey v r =>
      mark (hash g (M i) x = hash g (M i) (z M) ∧ Hard g r x (z M)) * w M) ≤
      ∑ j, avg (fun u => avg (fun M : Fin T → MatrixKey v r =>
        let M' := Function.update M i (force j (g x) (g u) (M i))
        mark (g (z M') = g u) * w M')) := by
  let changeAt := fun (M : Fin T → MatrixKey v r) m => Function.update M i m
  have c (M : Fin T → MatrixKey v r) := row g x
    (fun m => z (changeAt M m)) (fun m => w (changeAt M m)) (fun _ => pos _)
  have h := avg_mono c
  rw [avg_sum] at h
  rw [resample i]
  apply le_trans _ (h.trans_eq _)
  · apply le_of_eq
    simp only [event,changeAt,Function.update_self]
  · apply Finset.sum_congr rfl
    intro j _
    rw [avg_comm]
    apply avg_congr
    intro u
    conv_rhs => rw [resample i]
    simp only [reward,changeAt,Function.update_self,Function.update_idem]

end
end OwfCommit.TargetReductionCondition
