import OwfCommit.Arguments.Soundness.CircuitSoundness

/-! Exchange an initialized register and orthogonal response columns by an
explicit reflection. This fixes the action on their orthogonal complement. -/
namespace OwfCommit.ResponseReflection
open Matrix
noncomputable section
variable {d s : ℕ} (J V : Matrix (Fin d) (Fin s) ℂ)

def matrix : Operator d := 1 - (J - V) * (J - V)ᴴ

theorem hermitian : (matrix J V)ᴴ = matrix J V := by
  simp [matrix,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul]

/-- Conjugating both column families conjugates their reflection. -/
theorem transport (W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrix (W.val * J) (W.val * V) = W.val * matrix J V * W.valᴴ := by
  have unit : W.val * W.valᴴ = 1 := Unitary.coe_mul_star_self W
  unfold matrix
  rw [← Matrix.mul_sub,Matrix.conjTranspose_mul,Matrix.mul_sub W.val 1,Matrix.mul_one,Matrix.sub_mul,unit]
  simp only [Matrix.mul_assoc]

variable (input : Jᴴ * J = 1) (output : Vᴴ * V = 1) (apart : Jᴴ * V = 0)

private theorem reverse (apart : Jᴴ * V = 0) : Vᴴ * J = 0 := by
  simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose apart

include input apart in
theorem initialized : matrix J V * J = V := by
  have inner : (J - V)ᴴ * J = 1 := by rw [Matrix.conjTranspose_sub,Matrix.sub_mul,input,reverse J V apart,sub_zero]
  unfold matrix
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,inner,Matrix.mul_one]
  abel

include output apart in
theorem undo : matrix J V * V = J := by
  have inner : (J - V)ᴴ * V = -1 := by rw [Matrix.conjTranspose_sub,Matrix.sub_mul,apart,output,zero_sub]
  unfold matrix
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,inner,Matrix.mul_neg,Matrix.mul_one]
  abel

theorem fixed {v : ℕ} (X : Matrix (Fin d) (Fin v) ℂ) (hj : Jᴴ * X = 0) (hv : Vᴴ * X = 0) :
    matrix J V * X = X := by
  simp [matrix,Matrix.sub_mul,Matrix.conjTranspose_sub,Matrix.mul_assoc,hj,hv]

include input output apart in
theorem involution : matrix J V * matrix J V = 1 := by
  let W := J - V
  have gram : Wᴴ * W = 1 + 1 := by
    simp only [W,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
      input,output,apart,reverse J V apart]
    abel
  have double : W * Wᴴ * (W * Wᴴ) = W * Wᴴ + W * Wᴴ := by
    calc
      _ = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul]
  change (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,double]
  abel

include input output apart in
def gate : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨matrix J V,Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose,hermitian]
    exact involution J V input output apart)⟩

/-- The inclusion matrices of disjoint coordinate sets have zero
cross Gram matrix, including for empty workspaces. -/
theorem disjoint {a b h : ℕ} (u : Fin a ↪ Fin h) (v : Fin b ↪ Fin h)
    (different : ∀ i j, u i ≠ v j) :
    (ProverResponseLaw.insert u)ᴴ * ProverResponseLaw.insert v = 0 := by
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : k = u i
  · subst k
    simp [ProverResponseLaw.insert,different i j]
  · simp [ProverResponseLaw.insert,hi]

end
end OwfCommit.ResponseReflection
