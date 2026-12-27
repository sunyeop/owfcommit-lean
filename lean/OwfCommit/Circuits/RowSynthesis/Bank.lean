import OwfCommit.Circuits.RowSynthesis.Probe

/-! Controlled row matrices and initialized columns. The row index is
the second factor, so the prepared column has precisely one block per
public string. -/
namespace OwfCommit.RowSynthesisBank

open Matrix RowSynthesisProbe
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def bank (f : B → Matrix A C ℂ) : Matrix (A × B) C ℂ := fun p i => f p.2 p.1 i

omit [DecidableEq A] [DecidableEq B] in
theorem bank_pair (f : B → Matrix A C ℂ) (g : B → Matrix A D ℂ) :
    (bank f)ᴴ * bank g = ∑ b, (f b)ᴴ * g b := by
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm,Matrix.sum_apply]
  rfl

omit [DecidableEq A] in
theorem controlled (U : B → Matrix A A ℂ) (f : B → Matrix A C ℂ) :
    Matrix.blockDiagonal U * bank f = bank fun b => U b * f b := by
  ext ⟨i,b⟩ j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [bank]
  · intro a _ ne
    simp [Matrix.blockDiagonal_apply,Ne.symm ne]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem bank_mul [Fintype C] (f : B → Matrix A C ℂ) (T : Matrix C D ℂ) :
    bank f * T = bank fun b => f b * T := rfl

def fair (A B : Type) [DecidableEq A] [Fintype B] : Matrix (A × B) A ℂ :=
  bank fun _ => (Real.sqrt (Fintype.card B))⁻¹ • (1:Matrix A A ℂ)

omit [DecidableEq B] in
theorem fair_pair (f : B → Matrix A C ℂ) :
    (fair A B)ᴴ * bank f = (Real.sqrt (Fintype.card B))⁻¹ • ∑ b, f b := by
  simp only [fair,bank_pair,Matrix.conjTranspose_smul,star_trivial,
    Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,Finset.smul_sum]

theorem fair_controlled (U : B → Matrix A A ℂ) :
    (fair A B)ᴴ * Matrix.blockDiagonal U * fair A B =
      (Fintype.card B : ℝ)⁻¹ • ∑ b, U b := by
  rw [Matrix.mul_assoc]
  unfold fair
  rw [controlled,bank_pair]
  simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,← Finset.smul_sum,
    ← pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq B] in
theorem fair_gram [Nonempty B] :
    (fair A B)ᴴ * fair A B = 1 := by
  classical
  have h := fair_controlled (fun _ : B => (1:Matrix A A ℂ))
  have one : Matrix.blockDiagonal (fun _ : B => (1:Matrix A A ℂ)) = 1 := Matrix.blockDiagonal_one
  rw [one,Matrix.mul_one,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)] at h
  exact h

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem block_herm (U : B → Matrix A A ℂ) (herm : ∀ b, (U b)ᴴ = U b) :
    (Matrix.blockDiagonal U)ᴴ = Matrix.blockDiagonal U := by
  rw [Matrix.blockDiagonal_conjTranspose, show (fun b => (U b)ᴴ) = U from funext herm]

theorem block_gram (U : B → Matrix A A ℂ) (unit : ∀ b, (U b)ᴴ * U b = 1) :
    (Matrix.blockDiagonal U)ᴴ * Matrix.blockDiagonal U = 1 := by
  rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp only [unit]
  exact Matrix.blockDiagonal_one

end
end OwfCommit.RowSynthesisBank
