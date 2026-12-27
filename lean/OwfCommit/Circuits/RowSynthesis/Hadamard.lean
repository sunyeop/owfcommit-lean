import OwfCommit.Circuits.RowSynthesis.Bank
import OwfCommit.Circuits.Gates.FiniteGateSet

/-! One coherent probe as a literal Hadamard, controlled walk and
Hadamard. The matrices use the project's physical Hadamard convention. -/
namespace OwfCommit.RowSynthesisHadamard

open Matrix RowSynthesisBank RowSynthesisProbe RowSynthesisMoments FiniteGateSet
open scoped Classical Kronecker
open private OwfCommit.FiniteGateSet.hMatrix_adjoint OwfCommit.FiniteGateSet.hMatrix_unitary
  OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
noncomputable section
set_option maxHeartbeats 500000

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem mix (H : Matrix B B ℂ) (f : B → Matrix A C ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ H) * bank f =
      bank fun b => ∑ z, (H b z) • f z := by
  ext ⟨i,b⟩ j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [bank,Matrix.sum_apply]
  · intro k _ ne
    simp [Matrix.one_apply_ne (Ne.symm ne)]

def blank (A : Type) [DecidableEq A] {B : Type} [DecidableEq B] (z : B) :
    Matrix (A × B) A ℂ := bank fun b => if b = z then 1 else 0

theorem blank_gram (z : B) : (blank A z)ᴴ * blank A z = 1 := by
  rw [blank, bank_pair,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp
  · intro k _ ne
    simp [ne]

def had (A : Type) [DecidableEq A] := (1:Matrix A A ℂ) ⊗ₖ hMatrix

theorem had_gram : (had A)ᴴ * had A = 1 := by
  have h := OwfCommit.FiniteGateSet.hMatrix_unitary
  rw [OwfCommit.FiniteGateSet.hMatrix_adjoint] at h
  rw [had,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    OwfCommit.FiniteGateSet.hMatrix_adjoint,← Matrix.mul_kronecker_mul,h,
    Matrix.one_mul,Matrix.one_kronecker_one]

def choice (W : Matrix A A ℂ) (b : Bool) : Matrix A A ℂ := if b then W else 1

def query (W : Matrix A A ℂ) := had A * Matrix.blockDiagonal (choice W) * had A

theorem query_gram (W : Matrix A A ℂ) (g : Wᴴ * W = 1) :
    (query W)ᴴ * query W = 1 := by
  have unit (b : Bool) : (choice W b)ᴴ * choice W b = 1 := by
    cases b <;> simp [choice,g]
  rw [query,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (had A)ᴴ (had A),had_gram,Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.blockDiagonal _)ᴴ (Matrix.blockDiagonal _),block_gram _ unit, Matrix.one_mul,had_gram]

theorem query_blank (W : Matrix A A ℂ) :
    query W * blank A false = bank (test W) := by
  rw [query,Matrix.mul_assoc,Matrix.mul_assoc,had,blank,mix,controlled,mix]
  apply congrArg bank
  funext b
  simp only [Fintype.sum_bool,choice,hMatrix,Bool.and_false,Bool.and_true,Bool.false_eq_true,
    ite_false,ite_true, Matrix.one_mul]
  have fact : invSqrtTwo^2 = (1/2:ℂ) := by
    rw [pow_two,OwfCommit.FiniteGateSet.scale_square]
  ext i j : 1
  cases b <;> simp [test,phase, Matrix.smul_apply, Complex.real_smul] <;> ring_nf <;>
    rw [fact] <;> ring

end
end OwfCommit.RowSynthesisHadamard
