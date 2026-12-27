import OwfCommit.Model.PostQuantumOWF
import Mathlib.Tactic.Ring

/-!
# Hiding under polynomial repetition

Negligible tree and masking errors remain negligible after polynomially many repetitions.
Both the repetition bound and the error estimate may have finitely many exceptional lengths.
-/
namespace OwfCommit

open Filter Asymptotics
open scoped ENNReal

theorem negligible_shifted_pow_mul {p : ℕ → ℝ≥0∞} (hp : Negligible p) (k : ℕ) :
    Negligible (fun n : ℕ => (↑(n + 1) : ℝ≥0∞) ^ k * p n) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    refine (ih.param_mul.add ih).congr fun n => ?_
    change (n : ℝ≥0∞) * ((↑(n + 1) : ℝ≥0∞) ^ k * p n) +
      (↑(n + 1) : ℝ≥0∞) ^ k * p n = (↑(n + 1) : ℝ≥0∞) ^ (k + 1) * p n
    push_cast
    ring

/-- A common per-copy hiding bound survives a polynomial number of repetitions.
Both inequalities need only hold for sufficiently large security parameters. -/
theorem hiding_negligible_of_repetition {ε mask error : ℕ → ℝ≥0∞} {s : ℕ → ℕ} {k : ℕ}
    (hε : Negligible ε) (hmask : Negligible mask)
    (hs : ∀ᶠ n in atTop, s n ≤ (n + 1) ^ k)
    (herror : ∀ᶠ n in atTop, error n ≤ (s n : ℝ≥0∞) * (4 * ε n + mask n)) :
    Negligible error := by
  have hfour : Negligible (fun n => 4 * ε n) := by
    refine ((hε.add hε).add (hε.add hε)).congr fun n => ?_
    change (ε n + ε n) + (ε n + ε n) = 4 * ε n
    ring
  have hcopy : Negligible (fun n => 4 * ε n + mask n) := hfour.add hmask
  refine SuperpolynomialDecay.trans_eventuallyLE (Eventually.of_forall fun _ => zero_le)
    (superpolynomialDecay_zero _ _) (negligible_shifted_pow_mul hcopy k)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs, herror] with n hs herr
  exact herr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) zero_le)

end OwfCommit
