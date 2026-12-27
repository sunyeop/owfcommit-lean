import OwfCommit.Strings.External.AverageBase
import OwfCommit.Strings.Decay
import OwfCommit.Arguments.Soundness.ChallengeSoundness

/-!
# Removing the loss of two independent padded draws

The fixed length can be chosen externally, even noncomputably. Only
the envelope U is required to be polynomially bounded in this estimate.
-/
namespace OwfCommit.LengthAverage

open StringCommitment (indexWidth)
open LengthTail (Length)
open WordAlgorithmGrowth (Poly const)
open Filter
open scoped ENNReal

/-- Nonnegative terms allow restriction of the padded mean to any fixed
length `l ≤ u`. Each draw contributes one factor of `2^bits u`. -/
theorem square (u : ℕ) (v : ∀ i : Fin u, Length u i.val → ℝ)
    (nonneg : ∀ i l, 0 ≤ v i l) (l : ℕ) (le : l ≤ u) (g : ℝ)
    (local_bound : g^2 ≤ 2 * (l : ℝ) * ∑ i : Fin l, v (Fin.castLE le i) ⟨l,i.isLt,le⟩) :
    g^2 ≤ 2 * (u : ℝ) * (2^indexWidth u : ℝ)^2 * mean u v := by
  rw [mul_assoc (2 * (u : ℝ))]
  exact local_bound.trans (mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 le)
    (bound u v nonneg l le) (Finset.sum_nonneg fun _ _ => nonneg _ _) (by positivity))

theorem factor_poly {U : ℕ → ℕ} (p : Poly id U) :
    Poly id (fun n => 2 * U n * (2^indexWidth (U n))^2) := by
  have M : Poly id (fun n => 2^indexWidth (U n)) :=
    ((const id 2).mul (p.add (const id 1))).mono fun n =>
      ShiftedTargetHash.paddedSize_le_twice (Nat.succ_pos (U n))
  exact ((const id 2).mul p).mul (M.pow 2)

/-- A polynomial factor and a square root preserve negligibility. This
turns the pooled bit estimate into an absolute string gap bound. -/
theorem negligible {U : ℕ → ℕ} (p : Poly id U) (gap loss : ℕ → ℝ)
    (bound : ∀ n, (gap n)^2 ≤ 2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^2 * loss n)
    (small : Negligible (fun n => ENNReal.ofReal |loss n|)) :
    Negligible (fun n => ENNReal.ofReal |gap n|) := by
  let C : ℕ → ℕ := fun n => 2 * U n * (2^indexWidth (U n))^2
  obtain ⟨c,k,h⟩ := factor_poly p
  apply ChallengeSoundness.negligible_of_square
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul small (k+1))
  filter_upwards [eventually_ge_atTop c] with n hn
  have le : C n ≤ (n+1)^(k+1) := by
    rw [pow_succ']
    exact (h n).trans (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _)))
  have b : (gap n)^2 ≤ (C n : ℝ) * |loss n| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg (C n)))
    simpa only [C,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using bound n
  calc
    (ENNReal.ofReal |gap n|)^2 = ENNReal.ofReal ((gap n)^2) := by
      rw [← ENNReal.ofReal_pow (abs_nonneg (gap n)),sq_abs]
    _ ≤ ENNReal.ofReal ((C n : ℝ) * |loss n|) := ENNReal.ofReal_le_ofReal b
    _ = (C n : ℝ≥0∞) * ENNReal.ofReal |loss n| := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg (C n)),ENNReal.ofReal_natCast]
    _ ≤ (↑(n+1) : ℝ≥0∞)^(k+1) * ENNReal.ofReal |loss n| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le

end OwfCommit.LengthAverage
