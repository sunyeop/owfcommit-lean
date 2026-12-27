import OwfCommit.Circuits.RowSynthesis.Record
import OwfCommit.Circuits.RowSynthesis.Slice

/-! A common precision schedule for both branches of a switching query.
The grid is dyadic and the probe count is an explicit polynomial in the
coin denominator and inverse target tolerance. -/
namespace OwfCommit.RowSynthesisBudget

open Matrix ClassicalInteraction HeavyParentInstrument
open RowSynthesisCoin RowSynthesisBank RowSynthesisProjection
open RowSynthesisRewind RowSynthesisCorrection RowSynthesisRecord
open private OwfCommit.PermutationSampling.padded_le_twice from OwfCommit.Arguments.Permutations.PermutationSampling
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 600000

def probes (c : Coin) (r : ℕ) := 4*c.total*r^2
def width (c : Coin) (r : ℕ) := Nat.clog 2 (probes c r)
def grid (c : Coin) (r : ℕ) := 2^width c r

variable (c : Coin) {r : ℕ} (hr : 0 < r)

include hr in
theorem probes_pos : 0 < probes c r := by
  have := c.pos
  unfold probes
  positivity

theorem grid_lo : probes c r ≤ grid c r := Nat.le_pow_clog (by decide) _

include hr in
theorem grid_hi : grid c r ≤ 2 * probes c r :=
  OwfCommit.PermutationSampling.padded_le_twice (probes_pos c hr)

theorem margin : (c.total:ℝ)⁻¹ ≤ c.η := by
  have h : (1:ℝ) ≤ c.flips := by exact_mod_cast c.positive
  rw [Coin.η, ← one_div]
  exact div_le_div_of_nonneg_right h (by positivity)

include hr in
theorem enough_rewind : precision (probes c r) (c.mass*c.η) ≤ (r:ℝ)⁻¹ := by
  have h : 1/2 * (c.total:ℝ)⁻¹ ≤ c.mass*c.η :=
    mul_le_mul c.mass_ge (margin c) (by positivity) c.mass_pos.le
  have ht : (0:ℝ) < c.total := by exact_mod_cast c.pos
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [precision]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
  rw [probes]
  push_cast
  field_simp
  linarith

include hr in
theorem enough_record :
    sqError (1-2*c.η) (probes c r) (grid c r) ≤ ((r:ℝ)⁻¹)^2 := by
  have ht : (0:ℝ) < c.total := by exact_mod_cast c.pos
  have hn : (0:ℝ) < probes c r := by exact_mod_cast probes_pos c hr
  have g : (probes c r:ℝ) ≤ (grid c r:ℝ)^2 := by
    exact_mod_cast (grid_lo c (r := r)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have e : (grid c r:ℝ)⁻¹^2 ≤ (probes c r:ℝ)⁻¹ := by
    rw [inv_pow]
    simpa only [one_div] using one_div_le_one_div_of_le hn g
  have h : 2 * (c.total:ℝ)⁻¹ ≤ 2*c.η :=
    mul_le_mul_of_nonneg_left (margin c) (by norm_num)
  rw [sqError,sub_sub_cancel]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*(c.total:ℝ)⁻¹)).mpr
  calc
    _ ≤ 4 * (probes c r:ℝ)⁻¹ := by linarith only [e]
    _ ≤ _ := by rw [probes]; push_cast; field_simp; norm_num

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

include hr in
theorem rewind (y : Bits (w+1)) :
    ‖clean (pair P c y) (probes c r) - (pair P c y).polar‖ ≤ (r:ℝ)⁻¹ :=
  (RowSynthesisProjection.error P c y (probes_pos c hr)).trans (enough_rewind c hr)

include hr in
theorem record :
    ‖bank (column P c.η (probes c r) (grid c r)) - bank (ideal P c.η c.η_pos c.η_le)‖ ≤ (r:ℝ)⁻¹ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (RowSynthesisRecord.error P c.η_pos c.η_le (probes_pos c hr)
    ((probes_pos c hr).trans_le (grid_lo c))).trans (enough_record c hr)

end
end OwfCommit.RowSynthesisBudget
