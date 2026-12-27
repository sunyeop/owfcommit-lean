import OwfCommit.Simulation.SimulatorCost

/-! Exact chronological circuit substitution with an accumulated Euclidean
operator-norm error bound, including untouched reference registers. -/
namespace OwfCommit.SZKApproximateWord

open Matrix SimulatorCost RewindCircuit
open scoped Kronecker Matrix.Norms.L2Operator
noncomputable section

private def slice {d r : ℕ} (x : OpeningSpace (d*r)) (t : Fin r) : OpeningSpace d :=
  WithLp.toLp 2 fun i : Fin d => x.ofLp (finProdFinEquiv (i,t))

private theorem norm_square_slices {d r : ℕ} (x : OpeningSpace (d*r)) :
    ‖x‖^2 = ∑ t : Fin r, ‖slice x t‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, slice]
  rw [← (finProdFinEquiv (m := d) (n := r)).sum_comp]
  exact Fintype.sum_prod_type_right _

private theorem slice_clm_extend {d e r : ℕ} (A : Rect d e)
    (x : OpeningSpace (d*r)) (t : Fin r) :
    slice (clm (extend r A) x) t = clm A (slice x t) := by
  apply WithLp.ofLp_injective
  funext i
  change ((extend r A) *ᵥ x.ofLp) (finProdFinEquiv (i,t)) =
    (A *ᵥ fun j : Fin d => x.ofLp (finProdFinEquiv (j,t))) i
  simp only [Matrix.mulVec, dotProduct]
  rw [← (finProdFinEquiv (m := d) (n := r)).sum_comp, Fintype.sum_prod_type]
  simp only [extend, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Tensoring with an identity does not increase the induced Euclidean
operator norm. The proof sums the private-register estimate over orthogonal
reference slices and also covers the zero-dimensional reference. -/
theorem norm_extend_le {d e : ℕ} (r : ℕ) (A : Rect d e) :
    ‖extend r A‖ ≤ ‖A‖ := by
  change ‖clm (extend r A)‖ ≤ ‖A‖
  refine (clm (extend r A)).opNorm_le_bound (norm_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_square_slices (clm (extend r A) x), mul_pow, norm_square_slices x, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [slice_clm_extend]
  have bound : ‖clm A (slice x t)‖ ≤ ‖A‖ * ‖slice x t‖ := A.l2_opNorm_mulVec (slice x t)
  simpa only [mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr bound

theorem norm_clm_extend_le {d e : ℕ} (r : ℕ) (A : Rect d e) :
    ‖clm (extend r A)‖ ≤ ‖clm A‖ :=
  norm_extend_le r A

/-- Replace each forward instruction by an actual gate word. The tolerance
uses the Euclidean operator norm on the private register. -/
structure Substitution (ideal actual : GateSet) (w : ℕ) where
  word : ideal.Instruction w → List (Step actual w)
  error : ideal.Instruction w → ℝ
  approximates : ∀ op, ‖run (word op) - (ideal.gate op).val‖ ≤ error op

namespace Substitution

variable {ideal actual : GateSet} {w : ℕ} (D : Substitution ideal actual w)

def decodeStep (s : Step ideal w) : List (Step actual w) :=
  if s.2 then backward (D.word s.1) else D.word s.1

def decode (l : List (Step ideal w)) : List (Step actual w) :=
  l.flatMap D.decodeStep

def totalError (l : List (Step ideal w)) : ℝ :=
  (l.map fun s => D.error s.1).sum

theorem run_error_step (s : Step ideal w) :
    ‖run (D.decodeStep s) - step s‖ ≤ D.error s.1 := by
  obtain ⟨op,b⟩ := s
  cases b
  · exact D.approximates op
  · simpa only [decodeStep, Prod.snd, Prod.fst, ite_true, run_backward, step,
      ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] using D.approximates op

private theorem norm_unitary_le_one {n : ℕ} (A : Operator n) (unit : A * Aᴴ = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, unit, Matrix.l2_opNorm_conjTranspose] at h
  have one : ‖(1 : Operator n)‖ ≤ (1 : ℝ) := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  simpa only [pow_two, one_mul, ← h] using one

private theorem product_error {n : ℕ} (A B C E : Operator n) (hA : ‖A‖ ≤ 1) (hE : ‖E‖ ≤ 1) :
    ‖A * B - C * E‖ ≤ ‖A - C‖ + ‖B - E‖ := by
  have split : A * B - C * E = (A - C) * E + A * (B - E) := by noncomm_ring
  rw [split]
  calc
    _ ≤ ‖(A - C) * E‖ + ‖A * (B - E)‖ := norm_add_le _ _
    _ ≤ ‖A - C‖ * ‖E‖ + ‖A‖ * ‖B - E‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ _ := by
      simpa only [mul_one, one_mul] using add_le_add
        (mul_le_mul_of_nonneg_left hE (norm_nonneg (A - C)))
        (mul_le_mul_of_nonneg_right hA (norm_nonneg (B - E)))

/-- Each source step, including an inverse step, contributes its local
approximation error once to the actual chronological circuit. -/
theorem run_error (l : List (Step ideal w)) :
    ‖run (D.decode l) - run l‖ ≤ D.totalError l := by
  induction l with
  | nil => simp [decode, run, totalError]
  | cons s rest ih =>
    change ‖run (D.decodeStep s ++ D.decode rest) - run rest * step s‖ ≤ D.error s.1 + D.totalError rest
    rw [run_append]
    have idealNorm : ‖step s‖ ≤ 1 := by
      have bound := norm_unitary_le_one (run [s]) (run_unitary [s])
      simpa only [run, Matrix.one_mul] using bound
    have actualNorm := norm_unitary_le_one (run (D.decode rest)) (run_unitary (D.decode rest))
    calc
      _ ≤ ‖run (D.decode rest) - run rest‖ + ‖run (D.decodeStep s) - step s‖ :=
        product_error _ _ _ _ actualNorm idealNorm
      _ ≤ D.totalError rest + D.error s.1 := add_le_add ih (D.run_error_step s)
      _ = _ := add_comm _ _

theorem run_error_withReference (r : ℕ) (l : List (Step ideal w)) :
    ‖extend r (run (D.decode l) - run l)‖ ≤ D.totalError l :=
  (norm_extend_le r _).trans (D.run_error l)

end Substitution
end
end OwfCommit.SZKApproximateWord
