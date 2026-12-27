import OwfCommit.Simulation.VerifiedSimulation
import Mathlib.Tactic.Module

/-!
# A one-sided gentle measurement bound

This estimate compares the acceptance probabilities of one effect on a
normalized state and on its unnormalized correct part. It avoids a
division by the probability of predicting the transcript correctly.
-/
namespace OwfCommit.TranscriptBridge
open Matrix
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 500000

open private OwfCommit.VerifiedSimulation.score_nonneg
  OwfCommit.VerifiedSimulation.score_le_trace from OwfCommit.Simulation.VerifiedSimulation

variable {k : ℕ}

theorem test_nonneg {T ρ : Operator k} (ht : T.PosSemidef) (hp : ρ.PosSemidef) :
    0 ≤ (T * ρ).trace.re :=
  OwfCommit.VerifiedSimulation.score_nonneg ht hp

theorem test_le {T ρ : Operator k} (hc : (1-T).PosSemidef) (hp : ρ.PosSemidef) :
    (T * ρ).trace.re ≤ ρ.trace.re :=
  OwfCommit.VerifiedSimulation.score_le_trace hc hp

private theorem complete_square (B ρ : Operator k) (x : ℝ) :
    (x • (1 : Operator k) - (2:ℝ) • B) * ρ * (x • (1 : Operator k) - (2:ℝ) • B)ᴴ =
      x^2 • ρ - (2*x) • (ρ - (1-B) * ρ * (1-B)ᴴ) + (4-2*x) • (B * ρ * Bᴴ) := by
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
    star_trivial,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  module

/-- If an error branch has mass at most `e`, retaining only the other
branch decreases any effect's acceptance probability by at most
`2 * sqrt e`. The bound is independent of all register dimensions. -/
theorem gentle {ρ T : Operator k} (hp : ρ.PosSemidef) (hn : ρ.trace = 1)
    (ht : T.PosSemidef) (hc : (1-T).PosSemidef)
    (B : Operator k) {e : ℝ} (small : (B * ρ * Bᴴ).trace.re ≤ e) :
    (T * ρ).trace.re ≤ (T * ((1-B) * ρ * (1-B)ᴴ)).trace.re + 2 * Real.sqrt e := by
  let x := (T * ρ).trace.re - (T * ((1-B) * ρ * (1-B)ᴴ)).trace.re
  rw [add_comm,← sub_le_iff_le_add]
  change x ≤ 2 * Real.sqrt e
  rcases le_total x 0 with hx|hx
  · exact hx.trans (by positivity)
  have norm : (T * ρ).trace.re ≤ 1 := by simpa [hn] using test_le hc hp
  have hbad := hp.mul_mul_conjTranspose_same B
  have s := test_nonneg ht hbad
  have q := (test_le hc hbad).trans small
  have g := test_nonneg ht
    (hp.mul_mul_conjTranspose_same (x • (1 : Operator k) - (2:ℝ) • B))
  rw [complete_square] at g
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_smul,Complex.add_re,Complex.sub_re,Complex.real_smul,
    Complex.re_ofReal_mul] at g
  change 0 ≤ x^2 * (T * ρ).trace.re - 2*x*x + (4-2*x) * (T * (B * ρ * Bᴴ)).trace.re at g
  have h : x^2 ≤ 4*e := by
    linarith only [g, q, mul_nonneg hx s, mul_le_mul_of_nonneg_left norm (sq_nonneg x)]
  have he := Real.sq_sqrt (s.trans q)
  nlinarith only [h,he,Real.sqrt_nonneg e]

end
end OwfCommit.TranscriptBridge
