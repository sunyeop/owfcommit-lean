import OwfCommit.Strings.External.Average
import OwfCommit.Strings.First

/-!
# Averaging over an additional public input

The first sender call can see the supplied public value. Drawing it
independently costs a further factor equal to the padded alphabet size.
The bound holds pointwise in that value, including at security parameters
with zero envelope.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Index indexWidth choose)
open NPStreamGraphScore (scoreMean)
open WordAlgorithmGrowth (Poly const)
open Filter
open scoped ENNReal
open private OwfCommit.LengthAverage.uniform_sum from OwfCommit.Strings.External.AverageBase

theorem pooled {U : ℕ → ℕ} (n : ℕ) (v : Index U n → ℝ) (nonneg : ∀ s, 0 ≤ v s)
    (s : Index U n) (g : ℝ)
    (local_bound : g^2 ≤ 2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^2 * v s) :
    g^2 ≤ 2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^3 * scoreMean (choose U n) v := by
  have h := OwfCommit.LengthAverage.uniform_sum v
  change (Fintype.card (Fin (2^indexWidth (U n))) : ℝ) * scoreMean (choose U n) v = ∑ i, v i at h
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  have hv : v s ≤ (2^indexWidth (U n) : ℝ) * scoreMean (choose U n) v := by
    rw [h]
    exact Finset.single_le_sum (f := v) (fun i _ => nonneg i) (Finset.mem_univ s)
  refine local_bound.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
  ring

theorem negligible {U : ℕ → ℕ} (p : Poly id U) (gap loss : ℕ → ℝ)
    (bound : ∀ n, (gap n)^2 ≤ 2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^3 * loss n)
    (small : Negligible (fun n => ENNReal.ofReal |loss n|)) :
    Negligible (fun n => ENNReal.ofReal |gap n|) := by
  let M : ℕ → ℕ := fun n => 2^indexWidth (U n)
  apply LengthAverage.negligible p gap (fun n => (M n : ℝ) * loss n)
  · intro n
    refine (bound n).trans_eq ?_
    rw [show M n = 2^indexWidth (U n) from rfl,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have poly : Poly id M :=
    ((const id 2).mul (p.add (const id 1))).mono fun n =>
      ShiftedTargetHash.paddedSize_le_twice (Nat.succ_pos (U n))
  obtain ⟨c,k,h⟩ := poly
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul small (k+1))
  filter_upwards [eventually_ge_atTop c] with n hn
  have le : M n ≤ (n+1)^(k+1) := by
    rw [pow_succ']
    exact (h n).trans (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _)))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (M n) : (0 : ℝ) ≤ M n),
    ENNReal.ofReal_mul (Nat.cast_nonneg (M n)),ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le

end OwfCommit.PublicLength
