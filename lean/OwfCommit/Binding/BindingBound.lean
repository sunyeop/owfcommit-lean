import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error thresholds for collapse binding

Fix a proposed gap `d` with `0 < d ≤ 1`. If the collision term is at most `d^2 / 2`, each
recording error at most `d^2 / 8` and the tail at most `d / 8`, the compiler bound falls
strictly below `d`.
-/
namespace OwfCommit

/-- Both recording errors are O(s · b/(n+1)), where b=(d/s)^2.
    Once the public length dominates the fixed constant, each is small
    even on the squared scale required inside the compiler's square root. -/
theorem scaled_recording_error {d s C u : ℝ} (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hu : 0 < u) (huC : 32 * C ≤ u) :
    s * (4 * (C * (d / s)^2 / u)) ≤ d^2 / 8 := by
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs
  calc
    _ = (d^2 / s) * (4*C/u) := by field_simp
    _ ≤ d^2 * (1/8) := by
      exact mul_le_mul (div_le_self (sq_nonneg d) hs)
        ((div_le_iff₀ hu).mpr (by linarith)) (by positivity) (sq_nonneg d)
    _ = _ := by ring

/-- Negligible target-collision probability and the recording estimates
    are incompatible with a gap reaching its inverse-polynomial floor. -/
theorem compiler_below_gap {d col miss loss tail : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (hc : col ≤ d^2 / 2) (hm : miss ≤ d^2 / 8) (hl : loss ≤ d^2 / 8)
    (ht : tail ≤ d / 8) :
    tail + (1/2) * Real.sqrt (col + miss) + 2 * loss < d := by
  have hr : Real.sqrt (col + miss) ≤ d := (Real.sqrt_le_iff.mpr
    ⟨hd.le, by linarith only [hc, hm, sq_nonneg d]⟩)
  have hd2 : d^2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr h1)]
  linarith only [hr, hl, ht, hd2, hd]

end OwfCommit
