import OwfCommit.Extraction.SuccessBound.Honest
import OwfCommit.Extraction.SuccessBound.Single

/-! A trace bound for both recorded labels without a dimension factor.
One label is fixed at the first record, then the one-switch estimate
controls the second. The terminal test at this stage is the identity. -/
namespace OwfCommit.ExtractionBoundDouble

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundPaths ExtractionBoundMass ExtractionBoundSums ExtractionBoundHonest
open ExtractionBoundSingle
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d k r : ℕ} (S : Sender d) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (H : Transcript)

theorem double_start (j : Fin (r+1)) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    total (r := r+1) (k := k) (fun τ u v =>
      (push (doublePath S η hp hu H τ u v 0 j.val) ρ).trace.re) ≤ 4 * ρ.trace.re := by
  rw [total_by ExtractionBoundSums.first]
  have mass := record_mass (w := k+r) S η hp hu H (0+H.length) hρ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass (show (0:ℝ) ≤ 4 by norm_num))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have pos := push_pos (mark S η hp hu H x) hρ
  have hs := single_bound (k := k) (r := r+1) S η hp hu (fun _ => 1) H
    (fun _ _ _ => 1) x j (fun τ _ σ hσ => by
      simp only [score_one]
      exact tag_unique τ x (trace_pos hσ)) pos
  refine le_trans (le_of_eq ?_) (hs.trans ?_)
  · apply restrict_congr
    intro τ u v hx
    change lookup τ u = x at hx
    rw [double_zero,push_mul,hx,score_one]
  · refine le_trans (mul_le_mul_of_nonneg_left
      (single_mass (k := k) (r := r+1) S η hp hu H x j pos) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [mark_push,trace_scale]
    linarith

/-- Each prior honest step only contributes its known scale. Both
successful records together consume at most four times the arriving trace. -/
theorem double_mass (j : Fin r) (i : ℕ) (hi : i < j.val) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    total (r := r) (k := k) (fun τ u v =>
      (push (doublePath S η hp hu H τ u v i j.val) ρ).trace.re) ≤
        4 * growth η ^ i * ρ.trace.re := by
  induction r generalizing H i ρ with
  | zero => exact j.elim0
  | succ r ih =>
    cases i with
    | zero => simpa only [pow_zero,mul_one] using double_start (k := k) S η hp hu H j hρ
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hi).elim
      | succ j =>
        rw [total_step]
        simp only [Fin.val_succ,double_extend,push_mul]
        rw [pow_succ,← mul_assoc,mul_assoc _ (growth η),
          ← scaled_mass S η hu (k+r) H ρ, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro h _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro b _
        exact ih _ j i (Nat.lt_of_succ_lt_succ hi) (push_pos _ hρ)

end
end OwfCommit.ExtractionBoundDouble
