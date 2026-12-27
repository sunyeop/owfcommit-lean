import OwfCommit.Hashing.NativeTargetHash
import OwfCommit.Commitment.MaskHiding

/-!
# Hiding a bit alongside the shifted hash

The two joint distributions include the shifted hash value, the affine seed and the masked
bit. For every fixed key, compression by at least `n` bits bounds their total variation
distance by `maskHidingError n`.
-/
namespace OwfCommit.NativeTargetHash.Family

open scoped ENNReal

/-- Recover the fixed-width bit string carried by the native shifted hash's wire message. -/
def shiftedHashBits (F : Family) (n : ℕ) (key : F.Key n × Bits (F.input n))
    (x : Bits (F.width n)) : Bits (F.outputWidth n) :=
  fun i => (F.shiftedHash n key x).get (Fin.cast (F.shiftedHash_length n key x).symm i)

@[simp] theorem ofFn_shiftedHashBits (F : Family) (n : ℕ) (key : F.Key n × Bits (F.input n))
    (x : Bits (F.width n)) : List.ofFn (F.shiftedHashBits n key x) = F.shiftedHash n key x := by
  unfold shiftedHashBits
  rw [← List.ofFn_congr (F.shiftedHash_length n key x), List.ofFn_get]

/-- Distribution of the fixed-key native image, uniform affine seed, and masked bit. -/
noncomputable def maskedOutputLaw (F : Family) (n : ℕ) (key : F.Key n × Bits (F.input n))
    (b : Bool) : Bits (F.outputWidth n) × (Bits (F.width n) × Bool) × Bool → ℝ :=
  MaskHiding.law (F.shiftedHashBits n key) MaskHiding.affineMask b

theorem maskedOutputLaw_distance_le (F : Family) (n : ℕ) (key : F.Key n × Bits (F.input n)) :
    ENNReal.ofReal (MaskHiding.totalVariation (F.maskedOutputLaw n key false)
      (F.maskedOutputLaw n key true)) ≤ maskHidingError (F.width n - F.outputWidth n) := by
  have hwidth : F.outputWidth n ≤ F.width n := Nat.mul_le_mul_left _ (F.compresses n).le
  have hgap : F.width n = F.outputWidth n + (F.width n - F.outputWidth n) := by omega
  exact ENNReal.ofReal_le_ofReal (MaskHiding.totalVariation_affineMask_le hgap (F.shiftedHashBits n key))

theorem maskedOutputLaw_distance_le_parameter (F : Family) (n : ℕ)
    (key : F.Key n × Bits (F.input n)) :
    ENNReal.ofReal (MaskHiding.totalVariation (F.maskedOutputLaw n key false)
      (F.maskedOutputLaw n key true)) ≤ maskHidingError n := by
  apply (F.maskedOutputLaw_distance_le n key).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hgap : (n : ℝ) ≤ ((F.width n - F.outputWidth n : ℕ) : ℝ) := by exact_mod_cast F.gap n
  have hrate : -(Real.log 2 / 2) ≤ 0 := by
    exact neg_nonpos.mpr (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  exact mul_le_mul_of_nonpos_left hgap hrate

end OwfCommit.NativeTargetHash.Family
