import OwfCommit.Simulation.RewindCircuit

/-!
# Finite certificates for equality of matched branches

Agreement on the private matrix units fixes a Kraus action on all private
inputs. Decomposing a joint input into reference slices carries this
agreement to every reference dimension, including entangled inputs.
-/

namespace OwfCommit.KrausEquality

open ClassicalInteraction Matrix RewindCircuit
open scoped Kronecker

noncomputable section

private def action {α m n : Type*} [Fintype α] [Fintype m] [Fintype n]
    (K : α → Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun ρ := ∑ k, K k * ρ * (K k)ᴴ
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Apply a finite family of private Kraus operators. -/
def privateAction {d e : ℕ} {α : Type*} [Fintype α]
    (K : α → Rect d e) (ρ : Operator d) : Operator e :=
  action K ρ

/-- Entries of the images of matrix units are the Choi coefficients of the branch. -/
theorem privateAction_matrixUnit {d e : ℕ} {α : Type*} [Fintype α]
    (K : α → Rect d e) (i j : Fin d) (p q : Fin e) :
    privateAction K (Matrix.single i j 1) p q =
      ∑ k, K k p i * star (K k q j) := by
  change (∑ k, K k * Matrix.single i j (1 : ℂ) * (K k)ᴴ) p q = _
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro a _ ha
    simp [ha]
  · simp

theorem private_eq_of_matrixUnits {d e : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Rect d e) (L : β → Rect d e)
    (same : ∀ i j, privateAction K (Matrix.single i j 1) = privateAction L (Matrix.single i j 1))
    (ρ : Operator d) : privateAction K ρ = privateAction L ρ := by
  change action K ρ = action L ρ
  induction ρ using Matrix.induction_on' with
  | h_zero => rw [map_zero, map_zero]
  | h_add a b ha hb => rw [map_add, map_add, ha, hb]
  | h_std_basis i j z =>
    rw [← show z • Matrix.single i j (1 : ℂ) = Matrix.single i j z by simp, map_smul, map_smul]
    exact congrArg (z • ·) (same i j)

/-- The same Kraus family extended by the identity on the reference. -/
def referenceAction {d e r : ℕ} {α : Type*} [Fintype α]
    (K : α → Rect d e) (ρ : JointOperator d r) : JointOperator e r :=
  action (fun k => K k ⊗ₖ (1 : Operator r)) ρ

private def slice {d r : ℕ} (ρ : JointOperator d r) (u v : Fin r) : Operator d :=
  ρ.submatrix (fun i => (i, u)) (fun j => (j, v))

private theorem joint_eq_sum {d r : ℕ} (ρ : JointOperator d r) :
    ρ = ∑ u : Fin r, ∑ v : Fin r, slice ρ u v ⊗ₖ Matrix.single u v (1 : ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp [slice, Matrix.sum_apply, Matrix.single_apply, ite_and, mul_ite]

private theorem action_tensor {d e r : ℕ} {α : Type*} [Fintype α]
    (K : α → Rect d e) (A : Operator d) (T : Operator r) :
    action (fun k => K k ⊗ₖ (1 : Operator r)) (A ⊗ₖ T) = (action K A) ⊗ₖ T := by
  change (∑ k, (K k ⊗ₖ (1 : Operator r)) * (A ⊗ₖ T) *
    (K k ⊗ₖ (1 : Operator r))ᴴ) = (∑ k, K k * A * (K k)ᴴ) ⊗ₖ T
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  let tensor : Operator e →ₗ[ℂ] JointOperator e r := Matrix.kroneckerBilinear.flip T
  exact (map_sum tensor (fun k => K k * A * (K k)ᴴ) _).symm

theorem reference_eq_of_matrixUnits {d e r : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Rect d e) (L : β → Rect d e)
    (same : ∀ i j, privateAction K (Matrix.single i j 1) = privateAction L (Matrix.single i j 1))
    (ρ : JointOperator d r) : referenceAction K ρ = referenceAction L ρ := by
  rw [joint_eq_sum ρ]
  simp only [referenceAction, map_sum, action_tensor]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    congrArg (· ⊗ₖ Matrix.single u v (1 : ℂ)) (private_eq_of_matrixUnits K L same (slice ρ u v))

/-- The reference extension in flattened product coordinates. -/
def flattenedAction {d e r : ℕ} {α : Type*} [Fintype α]
    (K : α → Rect d e) (ρ : Operator (d*r)) : Operator (e*r) :=
  action (fun k => extend r (K k)) ρ

private theorem extend_sandwich {d e r : ℕ} (K : Rect d e) (ρ : JointOperator d r) :
    extend r K * jointToOperator ρ * (extend r K)ᴴ =
      jointToOperator ((K ⊗ₖ (1 : Operator r)) * ρ * (K ⊗ₖ (1 : Operator r))ᴴ) := by
  simp only [extend, jointToOperator, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]

theorem flattenedAction_joint {d e r : ℕ} {α : Type*} [Fintype α]
    (K : α → Rect d e) (ρ : JointOperator d r) :
    flattenedAction K (jointToOperator ρ) = jointToOperator (referenceAction K ρ) := by
  change (∑ k, extend r (K k) * jointToOperator ρ * (extend r (K k))ᴴ) =
    jointToOperator (∑ k, (K k ⊗ₖ (1 : Operator r)) * ρ * (K k ⊗ₖ (1 : Operator r))ᴴ)
  ext i j : 1
  simp only [jointToOperator, Matrix.sum_apply, Matrix.submatrix_apply]
  exact Finset.sum_congr rfl fun k _ => congrFun (congrFun (extend_sandwich (K k) ρ) i) j

theorem flattened_eq_of_matrixUnits {d e r : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Rect d e) (L : β → Rect d e)
    (same : ∀ i j, privateAction K (Matrix.single i j 1) = privateAction L (Matrix.single i j 1))
    (ρ : Operator (d*r)) : flattenedAction K ρ = flattenedAction L ρ := by
  let σ : JointOperator d r := ρ.submatrix finProdFinEquiv finProdFinEquiv
  have hρ : jointToOperator σ = ρ := by
    ext i j : 1
    change ρ (finProdFinEquiv (finProdFinEquiv.symm i))
      (finProdFinEquiv (finProdFinEquiv.symm j)) = ρ i j
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← hρ, flattenedAction_joint, flattenedAction_joint, reference_eq_of_matrixUnits K L same]

/-- Compose the initialized forward gate, the match projection, and each
final response-and-readout Kraus operator. -/
def matchedKraus {d : ℕ} (C : Circuit d) (j : Fin C.finish.rank) : Operator d :=
  C.finish.kraus j * (C.M * C.forward)

theorem matchedOutput_kraus {d r : ℕ} (C : Circuit d) (ρ : Operator (d*r)) :
    C.matchedOutput ρ = flattenedAction (matchedKraus C) ρ := by
  let P := extend r (C.M * C.forward)
  change (∑ j, extend r (C.finish.kraus j) * (P * ρ * Pᴴ) *
    (extend r (C.finish.kraus j))ᴴ) =
      ∑ j, extend r (matchedKraus C j) * ρ * (extend r (matchedKraus C j))ᴴ
  simp only [P, matchedKraus, extend_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A matrix-unit certificate aligns the measured branch of a physical
rewind circuit with the designated branch of an instrument. -/
theorem matchedOutput_eq_branch_of_matrixUnits {d r : ℕ} (C : Circuit d) (I : Instrument Bool d)
    (same : ∀ i j, privateAction (matchedKraus C) (Matrix.single i j 1) =
      privateAction (I.kraus true) (Matrix.single i j 1))
    (ρ : JointOperator d r) :
    C.matchedOutput (jointToOperator ρ) = jointToOperator (I.branch true ρ) := by
  rw [matchedOutput_kraus, flattened_eq_of_matrixUnits (matchedKraus C) (I.kraus true) same,
    flattenedAction_joint]
  rfl

end
end OwfCommit.KrausEquality
