import V19CHVIdealStrategy
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Uniform integer evaluation of the stopping depth for the inverse
power used by the native compiler. The integer and real expressions agree
exactly, including when the tail consumes all remaining rows. -/
namespace OwfCommit.V19CHVDiscreteCut

structure Parameters where
  cutoff : ℕ
  cutoff_ge : 2 ≤ cutoff
  coin : ℚ
  positive : 0 < coin
  small : coin < 1/4

theorem Parameters.positive_real (cfg : Parameters) : 0 < (cfg.coin : ℝ) := by
  exact_mod_cast cfg.positive

theorem Parameters.half_real (cfg : Parameters) : (cfg.coin : ℝ) ≤ 1/2 := by
  have h : cfg.coin ≤ 1/2 := by linarith [cfg.small]
  convert (Rat.cast_le (K := ℝ)).mpr h using 1
  norm_num

def tail (m n a : ℕ) (B : ℕ) := min m (Nat.clog 2 (2 * B * (n+1)^a))

def depth (m n a : ℕ) (B : ℕ) : Fin (m+1) :=
  ⟨m-tail m n a B,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem scale (n a B : ℕ) :
    (B : ℝ) / (inversePower n a / 2) = ↑(2 * B * (n+1)^a) := by
  unfold inversePower
  push_cast
  simp only [div_eq_mul_inv,mul_inv,inv_inv,← inv_pow]
  ring

theorem tail_eq (m n a B : ℕ) :
    tail m n a B = V19CHVIdealStrategy.tailLength m B (inversePower n a / 2) := by
  unfold tail V19CHVIdealStrategy.tailLength
  rw [scale,← Real.natCeil_logb_natCast]
  rfl

theorem depth_eq (m n a B : ℕ) :
    depth m n a B = V19CHVIdealStrategy.prefixDepth m B (inversePower n a / 2) := by
  apply Fin.ext
  change m-tail m n a B = m-V19CHVIdealStrategy.tailLength m B _
  rw [tail_eq]

end OwfCommit.V19CHVDiscreteCut
