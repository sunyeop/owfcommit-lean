import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Measuring the parity of opening shares

The change caused by measuring parity is a telescoping sum of changes from measuring
individual shares. Each term applies phase flips to the preceding shares. The identity also
holds for the signed gap of any final effect on a subnormalized state.
-/
namespace OwfCommit.XorHybrid

variable {ι : Type*}

/-- Measuring a basis-bit label and discarding the outcome preserves each
matrix entry whose row and column have the same label. -/
def dephase (b : ι → Bool) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if b i = b j then ρ i j else 0

/-- Conjugating by the bit's phase operator negates each cross-label entry. -/
def phaseFlip (b : ι → Bool) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if b i = b j then ρ i j else -ρ i j

def bitPhaseMatrix [DecidableEq ι] (b : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => if b i then -1 else 1)

theorem phaseFlip_eq_conjugation [Fintype ι] [DecidableEq ι] (b : ι → Bool)
    (ρ : Matrix ι ι ℂ) :
    phaseFlip b ρ = bitPhaseMatrix b * ρ * (bitPhaseMatrix b).conjTranspose := by
  ext i j
  cases hi : b i <;> cases hj : b j <;>
    simp [phaseFlip, bitPhaseMatrix, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]

/-- Parity of the shares at the given basis element. -/
def parityLabel : List (ι → Bool) → ι → Bool
  | [], _ => false
  | b :: bs, i => (b i).xor (parityLabel bs i)

/-- In the hybrid for a share, every preceding share has received its phase flip. -/
def shareDifferences : List (ι → Bool) → Matrix ι ι ℂ → List (Matrix ι ι ℂ)
  | [], _ => []
  | b :: bs, ρ => (ρ - dephase b ρ) :: shareDifferences bs (phaseFlip b ρ)

/-- Measuring the parity of the shares gives the telescoping
sum of single-share dephasing differences on the successive hybrid states. -/
theorem parity_dephasing_telescope (bs : List (ι → Bool)) (ρ : Matrix ι ι ℂ) :
    ρ - dephase (parityLabel bs) ρ = (shareDifferences bs ρ).sum := by
  induction bs generalizing ρ with
  | nil =>
    ext i j
    simp [parityLabel, dephase, shareDifferences]
  | cons b bs ih =>
    rw [shareDifferences, List.sum_cons, ← ih]
    ext i j
    cases hi : b i <;> cases hj : b j <;>
      cases hpi : parityLabel bs i <;> cases hpj : parityLabel bs j <;>
      simp [parityLabel, dephase, phaseFlip, hi, hj, hpi, hpj]

/-- The signed gap against an arbitrary final effect, including on a
subnormalized verified state. -/
theorem signed_gap_telescope [Fintype ι] (bs : List (ι → Bool)) (ρ E : Matrix ι ι ℂ) :
    (E * (ρ - dephase (parityLabel bs) ρ)).trace.re =
      ((shareDifferences bs ρ).map fun Δ => (E * Δ).trace.re).sum := by
  rw [parity_dephasing_telescope]
  generalize shareDifferences bs ρ = terms
  induction terms with
  | nil => simp
  | cons Δ terms ih => simp [mul_add, ih]

end OwfCommit.XorHybrid
