import OwfCommit.Circuits.RowSynthesis.Spectral
import OwfCommit.Circuits.RowSynthesis.Decision

/-! Approximation of the successful correction applied after the
Fourier label has been written. The initial Fourier amplitude is kept
separate to avoid a dimension factor in the final error. -/
namespace OwfCommit.RowSynthesisCorrection

open Matrix ClassicalInteraction EstimateConcentrationSpectrum RowSynthesisSpectral
open RowSynthesisDecision RowSynthesisMoments RowSynthesisProbe
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 600000

variable {A : Type} [Fintype A] [DecidableEq A] {d n m : ℕ}

def target (a : ℝ) (X : Operator d) :=
  (-a) • ((1 : Operator d) + CFC.sqrt (1 + a • X))⁻¹

def estimate (U : Matrix A A ℂ) (K : Matrix A (Fin d) ℂ) (a : ℝ) (n m : ℕ) :=
  transform U K (@rounded n a m)

def sqError (a : ℝ) (n m : ℕ) : ℝ :=
  (2 * (m : ℝ)⁻¹^2 + 2 * (n : ℝ)⁻¹) / (1-a)

theorem target_eigen {a x : ℝ} (ha : 0 ≤ a) (hu : a < 1)
    {X : Operator d} (pos : (1 + a • X).PosSemidef)
    (hx : -1 ≤ x) (Y : Operator d) (eig : X * Y = x • Y) :
    target a X * Y = (-corr a x) • Y := by
  have h : (1+a • X) * Y = (1+a*x) • Y := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,eig,smul_smul, add_smul,one_smul]
  have k : 0 ≤ 1+a*x := by nlinarith
  have e : (1+CFC.sqrt (1 + a • X)) * Y = (1+Real.sqrt (1+a*x)) • Y := by
    rw [Matrix.add_mul,Matrix.one_mul,sqrt_eigen pos k Y h, add_smul,one_smul]
  have unit : IsUnit (1+CFC.sqrt (1 + a • X)) :=
    (Matrix.PosDef.one.add_posSemidef (CFC.sqrt_nonneg _).posSemidef).isUnit
  rw [target,Matrix.smul_mul,inv_eigen unit (by positivity) Y e,smul_smul,
    corr,div_eq_mul_inv,neg_mul]

variable (U : Matrix A A ℂ) (K : Matrix A (Fin d) ℂ)
  (herm : Uᴴ = U) (unit : Uᴴ * U = 1) (iso : Kᴴ * K = 1)

include herm unit in
theorem lower : (1 + U).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1+U)
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,unit,herm] at h
  convert h.smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
  module

include herm unit in
theorem upper : (1 - U).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-U)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,unit,herm] at h
  convert h.smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
  module

include herm unit iso in
theorem bounds :
    (1+Kᴴ*U*K).PosSemidef ∧ (1-Kᴴ*U*K).PosSemidef := by
  have lo := (lower U herm unit).conjTranspose_mul_mul_same K
  have hi := (upper U herm unit).conjTranspose_mul_mul_same K
  rw [Matrix.mul_add,Matrix.mul_one, Matrix.add_mul,iso] at lo
  rw [Matrix.mul_sub,Matrix.mul_one, Matrix.sub_mul,iso] at hi
  exact ⟨lo,hi⟩

include herm unit iso in
theorem error_gram {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) (hn : 0 < n) (hm : 0 < m) :
    let D := estimate U K a n m - target a (Kᴴ * U * K)
    Dᴴ * D ≤ sqError a n m • (1:Operator d) := by
  let X := Kᴴ * U * K
  obtain ⟨lo,hi⟩ := bounds U K herm unit iso
  have self : X.IsHermitian := by
    unfold X Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      herm,Matrix.mul_assoc]
  have base : (X - (-1:ℝ) • (1:Operator d)).PosSemidef := by
    rw [neg_one_smul,sub_neg_eq_add,add_comm]
    exact lo
  have pos : (1+a • X).PosSemidef := by
    have h := (lo.smul ha).add ((Matrix.PosSemidef.one : (1:Operator d).PosSemidef).smul
      (sub_nonneg.mpr hu.le))
    change (a • (1+X) + (1-a) • (1:Operator d)).PosSemidef at h
    convert h using 1
    module
  let R := spectral X self
  apply axis_square_bound R
  intro i
  have hx := bound_below R base i
  refine ⟨response (@rounded n a m) (R.value i) - (-corr a (R.value i)), ?_,
    (le_div_iff₀ (sub_pos.mpr hu)).mpr ?_⟩
  · change (estimate U K a n m - target a X) * R.axis i = _
    rw [Matrix.sub_mul,estimate,transform_eigen U K herm unit iso _ _ _ (R.eigen i),
      target_eigen ha hu pos hx _ (R.eigen i),← sub_smul]
  · rw [mul_comm]
    exact correction_error ha hu.le hn hm ⟨hx,value_le R hi i⟩

end
end OwfCommit.RowSynthesisCorrection
