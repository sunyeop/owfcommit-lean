import OwfCommit.Circuits.RowSynthesis.Moments
import Mathlib.Analysis.Matrix.Order

/-! A single walk register is reused by every controlled query. The
probe history remains coherent until a scalar mark is applied and the
queries are reversed. -/
namespace OwfCommit.RowSynthesisProbe

open Matrix RowSynthesisMoments
noncomputable section
set_option maxHeartbeats 500000

variable {A B C : Type} [Fintype A] [DecidableEq A]

/-- Real part of a unitary, as a self-adjoint operator. -/
def realPart (W : Matrix A A ℂ) : Matrix A A ℂ := (1/2 : ℝ) • (W + Wᴴ)

/-- A fresh probe wire, Hadamard, controlled query, Hadamard. -/
def test (W : Matrix A A ℂ) (b : Bool) : Matrix A A ℂ :=
  (1/2 : ℝ) • (1 + phase b • W)

def path (W : Matrix A A ℂ) : (n : ℕ) → Bits n → Matrix A A ℂ
  | 0, _ => 1
  | n+1, h => path W n (Fin.tail h) * test W (h 0)

/-- The all-zero probe block after reversing the tests. -/
def marked (W : Matrix A A ℂ) {n : ℕ} (m : Bits n → ℝ) : Matrix A A ℂ :=
  ∑ h, m h • ((path W n h)ᴴ * path W n h)

variable (W : Matrix A A ℂ) (gram : Wᴴ * W = 1) (cogram : W * Wᴴ = 1)

include gram in
theorem test_gram (b : Bool) :
    (test W b)ᴴ * test W b = (1/2 : ℝ) • (1 + phase b • realPart W) := by
  cases b <;> simp only [test,phase,Bool.false_eq_true,ite_true,ite_false,
    realPart,Matrix.conjTranspose_smul,star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.one_mul,gram] <;> module

include gram cogram in
theorem commutes (b : Bool) : realPart W * test W b = test W b * realPart W := by
  simp only [test,realPart, Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one,Matrix.one_mul,gram,cogram]
  module

include gram cogram in
theorem eigen (x : ℝ) (n : ℕ) (h : Bits n) (E : Matrix A B ℂ)
    (he : realPart W * E = x • E) :
    ((path W n h)ᴴ * path W n h) * E = weight x n h • E := by
  induction n generalizing E with
  | zero => simp [path,weight]
  | succ n ih =>
    let b := h 0
    have next : realPart W * (test W b * E) = x • (test W b * E) := by
      rw [← Matrix.mul_assoc,commutes W gram cogram,Matrix.mul_assoc,he,Matrix.mul_smul]
    let T := path W n (Fin.tail h)
    rw [path, Matrix.conjTranspose_mul,weight]
    calc
      _ = (test W b)ᴴ * ((Tᴴ * T) * (test W b * E)) := by simp only [T,b,Matrix.mul_assoc]
      _ = _ := by
        rw [show (Tᴴ * T) * (test W b * E) = _ from ih (Fin.tail h) _ next,
          Matrix.mul_smul,← Matrix.mul_assoc,test_gram W gram,Matrix.smul_mul,
          Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,he]
        unfold prob b
        module

include gram cogram in
theorem marked_eigen (x : ℝ) {n : ℕ} (m : Bits n → ℝ) (E : Matrix A B ℂ)
    (he : realPart W * E = x • E) :
    marked W m * E = response m x • E := by
  simp only [marked, Matrix.sum_mul, Matrix.smul_mul,eigen W gram cogram x _ _ E he,
    smul_smul,response,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

variable [Fintype B] [DecidableEq B]

/-- Reflection about a space prepared by an isometry. -/
def reflect (K : Matrix A B ℂ) := K * Kᴴ + K * Kᴴ - 1

def walk (U : Matrix A A ℂ) (K : Matrix A B ℂ) := reflect K * U

omit [Fintype A] [DecidableEq B] in
theorem reflect_herm (K : Matrix A B ℂ) : (reflect K)ᴴ = reflect K := by
  simp [reflect,Matrix.conjTranspose_mul]

theorem reflect_square (K : Matrix A B ℂ) (hK : Kᴴ * K = 1) : reflect K * reflect K = 1 := by
  have idem : (K*Kᴴ)*(K*Kᴴ) = K*Kᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc K Kᴴ K,hK,Matrix.mul_one]
  rw [reflect]
  simp only [Matrix.sub_mul,Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
    Matrix.mul_add,idem]
  abel

theorem walk_gram (U : Matrix A A ℂ) (K : Matrix A B ℂ) (hU : Uᴴ * U = 1)
    (hK : Kᴴ * K = 1) : (walk U K)ᴴ * walk U K = 1 := by
  rw [walk,Matrix.conjTranspose_mul,reflect_herm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (reflect K),reflect_square K hK, Matrix.one_mul,hU]

theorem walk_cogram (U : Matrix A A ℂ) (K : Matrix A B ℂ) (hU : U * Uᴴ = 1)
    (hK : Kᴴ * K = 1) : walk U K * (walk U K)ᴴ = 1 := by
  rw [walk,Matrix.conjTranspose_mul,reflect_herm,Matrix.mul_assoc,
    ← Matrix.mul_assoc U,hU,Matrix.one_mul,reflect_square K hK]

theorem realPart_walk (U : Matrix A A ℂ) (K : Matrix A B ℂ) (herm : Uᴴ = U)
    (hK : Kᴴ * K = 1) :
    realPart (walk U K) * K = K * (Kᴴ * U * K) := by
  rw [realPart,walk,Matrix.conjTranspose_mul,reflect_herm,herm]
  simp only [reflect,Matrix.smul_mul,Matrix.sub_mul, Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_add, Matrix.mul_assoc,hK,Matrix.mul_one]
  module

def transform (U : Matrix A A ℂ) (K : Matrix A B ℂ) {n : ℕ} (m : Bits n → ℝ) :=
  Kᴴ * marked (walk U K) m * K

/-- An arbitrary rectangular eigencolumn, possibly a whole eigenspace,
is multiplied by the finite Bernoulli average of the mark. -/
theorem transform_eigen (U : Matrix A A ℂ) (K : Matrix A B ℂ) (herm : Uᴴ = U)
    (unit : Uᴴ * U = 1) (hK : Kᴴ * K = 1)
    {n : ℕ} (m : Bits n → ℝ) (x : ℝ) (E : Matrix B C ℂ)
    (he : (Kᴴ * U * K) * E = x • E) :
    transform U K m * E = response m x • E := by
  have co : U * Uᴴ = 1 := by rw [herm]; rwa [herm] at unit
  have eig : realPart (walk U K) * (K * E) = x • (K * E) := by
    rw [← Matrix.mul_assoc,realPart_walk U K herm hK,Matrix.mul_assoc,he,Matrix.mul_smul]
  rw [transform,Matrix.mul_assoc,Matrix.mul_assoc,marked_eigen _ (walk_gram _ _ unit hK)
    (walk_cogram _ _ co hK) x m _ eig, Matrix.mul_smul,← Matrix.mul_assoc,hK,Matrix.one_mul]

end
end OwfCommit.RowSynthesisProbe
