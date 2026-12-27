import OwfCommit.Circuits.RowSynthesis.Bank
import OwfCommit.Extraction.CHV.FullSpaceNode

/-! One common signed row implements both the initial Fourier read
and the compressed bias queried in the subsequent correction. -/
namespace OwfCommit.RowSynthesisFourier

open Matrix ClassicalInteraction InteractiveHashing HeavyParentInstrument
open CHVIdealStrategy RowSynthesisMoments RowSynthesisBank
open scoped Classical ComplexOrder MatrixOrder
open private OwfCommit.CHVIdealStrategy.chi OwfCommit.CHVIdealStrategy.chi_comm
  OwfCommit.CHVIdealStrategy.count from OwfCommit.Extraction.CHV.IdealStrategy
noncomputable section
set_option maxHeartbeats 600000

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
local notation "R" => CHVFullSpaceNode.rows P
local notation "D" => CHVFullSpaceNode.dim P

/-- Conjugate the reply phase by the unmodified, full-space row
unitary. In particular this retains dirty inputs during the probes. -/
theorem row_gate (h : Bits w) :
    signedEffect R h = (CHVFullSpaceNode.gate P h)ᴴ *
      ((2:ℝ) • CHVFullSpaceNode.binaryProjector P false - 1) *
      CHVFullSpaceNode.gate P h := by
  rw [signedEffect,CHVFullSpaceNode.effect_full,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,CHVFullSpaceNode.gate_gram]
  module

theorem row_herm (h : Bits w) : (signedEffect R h)ᴴ = signedEffect R h := by
  rw [signedEffect,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_add,
    (effect_positive R h false).isHermitian]

def twist (y : Bits (w+1)) (h : Bits w) :=
  phase (want y h) • signedEffect R h

theorem twist_herm (y : Bits (w+1)) (h : Bits w) :
    (twist P y h)ᴴ = twist P y h := by
  rw [twist,Matrix.conjTranspose_smul,star_trivial,row_herm]

theorem twist_unit (y : Bits (w+1)) (h : Bits w) :
    (twist P y h)ᴴ * twist P y h = 1 := by
  have square := CHVFullSpaceNode.signed_square P h
  rw [twist_herm,twist,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two (signedEffect R h),square]
  cases want y h <;> simp [phase]

def oracle (y : Bits (w+1)) := Matrix.blockDiagonal (twist P y)

theorem compressed (y : Bits (w+1)) :
    (fair (Fin D) (Bits w))ᴴ * oracle P y * fair (Fin D) (Bits w) =
      (2:ℝ) • bias R y := by
  rw [oracle,fair_controlled,bias_fourier,smul_smul]
  change (Fintype.card (Bits w):ℝ)⁻¹ • ∑ h, twist P y h =
    ((2:ℝ)*(2*(Fintype.card (Bits w):ℝ))⁻¹) • ∑ h, twist P y h
  congr 1
  field_simp

def coefficient (y : Bits (w+1)) (h : Bits w) : ℝ :=
  (Real.sqrt (Fintype.card (Bits (w+1))))⁻¹ * phase (want y h)

theorem coefficient_walsh (y : Bits (w+1)) (h : Bits w) :
    (coefficient y h : ℂ) = CHVQueryExecution.walsh (w+1) y (cons true h) := by
  have e : phase (want y h) = phase (innerProduct y (cons true h)) :=
    OwfCommit.CHVIdealStrategy.chi_comm _ _
  rw [coefficient,e]
  unfold CHVQueryExecution.walsh
  cases innerProduct y (cons true h) <;> simp [phase]

def fourier (y : Bits (w+1)) :=
  ∑ h : Bits w, coefficient y h •
    (signedEffect R h * ((Real.sqrt (Fintype.card (Bits w)))⁻¹ • (1:Operator D)))

private theorem scale {x : ℝ} (hp : 0 < x) :
    (Real.sqrt (2*x))⁻¹ * (Real.sqrt x)⁻¹ = Real.sqrt 2 * (2*x)⁻¹ := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  simp only [Real.sq_sqrt hp.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem fourier_eq (y : Bits (w+1)) : fourier P y = Real.sqrt 2 • bias R y := by
  have card : Fintype.card (Bits (w+1)) = 2 * Fintype.card (Bits w) := by
    rw [← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (w+1) => Bool)),Fintype.card_prod,Fintype.card_bool]
  rw [fourier,bias_fourier,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [coefficient,card,Nat.cast_mul,Nat.cast_ofNat,Matrix.mul_smul,Matrix.mul_one,smul_smul,smul_smul]
  change (_ * phase (want y h) * _) • signedEffect R h =
    (Real.sqrt 2 * (2*(Fintype.card (Bits w):ℝ))⁻¹ * phase (want y h)) • signedEffect R h
  rw [mul_right_comm,scale (by positivity)]

/-- The Fourier outcomes form an isometry, so the uniform correction
bound is charged just once even for exponentially many labels. -/
theorem complete :
    ∑ y : Bits (w+1), (fourier P y)ᴴ * fourier P y = 1 := by
  have herm (y : Bits (w+1)) : (bias R y)ᴴ = bias R y := by
    rw [bias,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,
      Matrix.conjTranspose_one,(meanEffect_positive R y).isHermitian]
  simp_rw [fourier_eq,Matrix.conjTranspose_smul,star_trivial,herm,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← pow_two]
  rw [← Finset.smul_sum,CHVFullSpaceNode.bias_parseval_eq,smul_smul]
  norm_num

end
end OwfCommit.RowSynthesisFourier
