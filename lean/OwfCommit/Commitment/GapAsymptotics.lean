import OwfCommit.Model.PostQuantumOWF

/-!
# Inverse-polynomial witnesses to failure of negligibility

Section 8 fixes one exponent for infinitely many security parameters when a
collapse-binding gap is nonnegligible. The same criterion rules out an
inverter with inverse-polynomial success on an infinite subsequence.
-/

namespace OwfCommit

open Filter
open scoped ENNReal Topology

/-- Eventual bounds by every inverse power characterize superpolynomial decay.
    The shift gives a positive finite denominator at every security parameter. -/
theorem negligible_iff_eventually_lt_inv_pow {p : ℕ → ℝ≥0∞} :
    Negligible p ↔ ∀ k : ℕ, ∀ᶠ n in atTop, p n < (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k := by
  constructor
  · intro hp k
    have hsmall := (hp (k + 1)).eventually_lt_const (show (0 : ℝ≥0∞) < 1 by simp)
    filter_upwards [hsmall, eventually_ge_atTop (2 ^ k), eventually_ge_atTop 1]
      with n hn hpow hnpos
    have hnat : (n + 1) ^ k ≤ n ^ (k + 1) := calc
      (n + 1) ^ k ≤ (n * 2) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = n ^ k * 2 ^ k := mul_pow _ _ _
      _ ≤ n ^ k * n := Nat.mul_le_mul_left _ hpow
      _ = n ^ (k + 1) := (pow_succ _ _).symm
    have hcast : (↑(n + 1) : ℝ≥0∞) ^ k ≤ (n : ℝ≥0∞) ^ (k + 1) := by
      exact_mod_cast hnat
    rw [← ENNReal.inv_pow, ← one_div]
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by finiteness))).2
    exact (mul_le_mul_right hcast (p n)).trans_lt (by simpa [mul_comm] using hn)
  · intro hp k
    have hinv : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hp (k + 1)] with n hn
    have hbase : (n : ℝ≥0∞) ≤ ↑(n + 1) := by exact_mod_cast Nat.le_succ n
    calc
      (n : ℝ≥0∞) ^ k * p n ≤ (↑(n + 1) : ℝ≥0∞) ^ k * (↑(n + 1) : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        gcongr
      _ ≤ (↑(n + 1) : ℝ≥0∞)⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← ENNReal.inv_pow]
        exact (mul_le_mul_left (ENNReal.mul_inv_le_one _) _).trans_eq (one_mul _)

/-- One fixed inverse power lower-bounds a nonnegligible gap infinitely often. -/
theorem not_negligible_iff_frequently_inv_pow_le {p : ℕ → ℝ≥0∞} :
    ¬ Negligible p ↔ ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤ p n := by
  simp only [negligible_iff_eventually_lt_inv_pow, Classical.not_forall,
    Filter.not_eventually, not_lt]

/-- A negligible success probability cannot meet any fixed inverse power infinitely often. -/
theorem Negligible.not_frequently_inv_pow_le {p : ℕ → ℝ≥0∞} (hp : Negligible p) (k : ℕ) :
    ¬ ∃ᶠ n : ℕ in atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤ p n :=
  fun h => (not_negligible_iff_frequently_inv_pow_le.mpr ⟨k, h⟩) hp

end OwfCommit
