import OwfCommit.Strings.Model
import OwfCommit.Arguments.Implementation.Jobs
import OwfCommit.Hashing.ShiftedTargetHash
import OwfCommit.Commitment.ExponentialHiding
import OwfCommit.Commitment.HidingBound

/-! The number of fair index outcomes is at most twice the string
length plus two. Removing its reciprocal preserves negligible decay. -/
namespace OwfCommit.StringCommitment

open Filter
open scoped ENNReal
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmJoin (size)
open ArgumentImplementationJobs (unary_room)

theorem length_poly {m : ℕ → ℕ} (M : Generated m) :
    ∃ c k : ℕ, ∀ n, m n ≤ c * (n + 1)^k :=
  size (unary_room id) M

theorem restore {m : ℕ → ℕ} (M : Generated m) (g : ℕ → ℝ)
    (small : Negligible (fun n => ENNReal.ofReal |((2^indexWidth (m n) : ℕ) : ℝ)⁻¹ * g n|)) :
    Negligible (fun n => ENNReal.ofReal |g n|) := by
  have L : Poly id m := length_poly M
  have D : Poly id (fun n => 2^indexWidth (m n)) :=
    ((const id 2).mul (L.add (const id 1))).mono fun n =>
      ShiftedTargetHash.paddedSize_le_twice (Nat.succ_pos (m n))
  obtain ⟨c,k,bound⟩ := D
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul small (k+1))
  filter_upwards [eventually_ge_atTop c] with n hn
  let p : ℕ := 2^indexWidth (m n)
  have hp : (p : ℝ) ≠ 0 := by unfold p; positivity
  have le : p ≤ (n+1)^(k+1) := by
    rw [pow_succ']
    exact (bound n).trans (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _)))
  calc
    ENNReal.ofReal |g n| = (p : ℝ≥0∞) * ENNReal.ofReal |(p : ℝ)⁻¹ * g n| := by
      rw [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_mul (Nat.cast_nonneg p),
        abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), ← mul_assoc,
        mul_inv_cancel₀ hp, one_mul]
    _ ≤ (↑(n+1) : ℝ≥0∞)^(k+1) * ENNReal.ofReal |(p : ℝ)⁻¹ * g n| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le

end OwfCommit.StringCommitment
