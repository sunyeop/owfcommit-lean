import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Successive square roots of a phase

The phase sequence starts at `i` and each later phase squares to its predecessor. Applying a
unit phase on each control bit and its conjugate on their XOR implements the squared phase
controlled by their conjunction.
-/
namespace OwfCommit.SZKPhaseAngles

noncomputable section

/-- The elementary dyadic phase, with level zero denoting the phase gate `S`. -/
def angle (level : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi : ℂ) / (2 : ℂ) ^ (level + 1)))

@[simp] theorem angle_zero : angle 0 = Complex.I := by
  simpa [angle, mul_comm] using Complex.exp_pi_div_two_mul_I

theorem angle_square (n : ℕ) : angle (n + 1) * angle (n + 1) = angle n := by
  unfold angle
  rw [← Complex.exp_add]
  congr 1
  rw [pow_succ (2 : ℂ) (n + 1)]
  have nonzero : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp; ring

@[simp] theorem angle_unit (n : ℕ) : angle n * star (angle n) = 1 := by
  simp only [angle, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have realParameter :
      (starRingEnd ℂ) ((Real.pi : ℂ) / (2 : ℂ) ^ (n + 1)) =
        (Real.pi : ℂ) / (2 : ℂ) ^ (n + 1) := by
    simp only [map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [map_mul, Complex.conj_I, realParameter, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- Square-root phase correction across a shifted control bit. -/
theorem switch_identity (b a : Bool) (z : ℂ) (unit : z * star z = 1) :
    (if a then z else 1) * (if Bool.xor b a then star z else 1) *
      (if b then z else 1) = if a && b then z * z else 1 := by
  have unit' : star z * z = 1 := by rwa [mul_comm]
  cases a <;> cases b
  · change 1 * 1 * 1 = (1 : ℂ)
    simp
  · change 1 * star z * z = 1
    rw [one_mul, unit']
  · change z * star z * 1 = 1
    rw [mul_one, unit]
  · change z * 1 * z = z * z
    rw [mul_one]

end

end OwfCommit.SZKPhaseAngles
