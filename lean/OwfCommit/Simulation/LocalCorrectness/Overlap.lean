import OwfCommit.Simulation.RewindCircuit

/-! Initialized columns can be tested on the path rows alone. Isometry
of the physical word accounts for all amplitudes leaking into unused rows. -/
namespace OwfCommit.LocalSimulation
open ClassicalInteraction Matrix RewindCircuit
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d e w : ℕ}

/-- The error is exactly the norm of the Hermitian overlap defect, after
squaring. The factor two below comes only from the triangle inequality. -/
theorem squared_overlap (A B : Rect d e) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ‖A-B‖^2 = ‖(1 - Aᴴ * B) + (1 - Aᴴ * B)ᴴ‖ := by
  rw [pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self]
  congr 1
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ha,hb,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  abel

theorem overlap_bound (A B : Rect d e) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    {ε : ℝ} (pos : 0 ≤ ε) (fit : ‖1 - Aᴴ * B‖ ≤ ε^2/2) : ‖A-B‖ ≤ ε := by
  refine (sq_le_sq₀ (norm_nonneg _) pos).mp ?_
  rw [squared_overlap A B ha hb]
  refine (norm_add_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  linarith only [fit]

/-- Read the block of output amplitudes corresponding to one record. -/
def slot (B : Rect d (e*w)) (s : Fin w) : Rect d e :=
  fun i j => B (finProdFinEquiv (i,s)) j

theorem overlap_slots (A B : Rect d (e*w)) :
    Aᴴ * B = ∑ s : Fin w, (slot A s)ᴴ * slot B s := by
  ext i j : 1
  rw [Matrix.mul_apply,← (finProdFinEquiv : Fin e × Fin w ≃ _).sum_comp,
    Fintype.sum_prod_type,Matrix.sum_apply,Finset.sum_comm]
  simp [slot,Matrix.mul_apply,Matrix.conjTranspose_apply]

end
end OwfCommit.LocalSimulation
