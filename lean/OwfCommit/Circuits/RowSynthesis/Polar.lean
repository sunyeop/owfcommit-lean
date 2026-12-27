import OwfCommit.Circuits.RowSynthesis.Spectral
import OwfCommit.Circuits.RowSynthesis.Bank

/-! The normalized projection is a sign transform on a pair of
reflections. Only positive eigenvalues of the compressed Gram enter the
proof. All zero eigenspaces of the larger workspace are allowed. -/
namespace OwfCommit.RowSynthesisPolar

open Matrix ClassicalInteraction RowSynthesisSpectral RowSynthesisBank RowSynthesisProbe
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 600000

variable {A : Type} [Fintype A] [DecidableEq A] {d : ℕ}

structure Pair (A : Type) [Fintype A] (d : ℕ) where
  J : Matrix A (Fin d) ℂ
  P : Matrix A A ℂ
  iso : Jᴴ * J = 1
  herm : Pᴴ = P
  proj : P * P = P
  positive : (Jᴴ * P * J).PosDef

namespace Pair
variable (L : Pair A d)

def gram := L.Jᴴ * L.P * L.J
def root := CFC.sqrt L.gram
def polar := L.P * L.J * L.root⁻¹
def signal := L.P + L.J * L.Jᴴ - 1
def oracle : Bool → Matrix A A ℂ
  | false => L.P + L.P - 1
  | true => reflect L.J

omit [DecidableEq A] in
theorem root_herm : L.rootᴴ = L.root := (CFC.sqrt_nonneg _).posSemidef.isHermitian

omit [DecidableEq A] in
theorem root_square : L.root * L.root = L.gram :=
  CFC.sqrt_mul_sqrt_self _ L.positive.posSemidef.nonneg

omit [DecidableEq A] in
theorem det : IsUnit L.root.det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [pow_two,L.root_square]
  exact L.positive.isUnit

omit [DecidableEq A] in
theorem gram_root : L.gram * L.root⁻¹ = L.root := by
  rw [← L.root_square,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ L.det, Matrix.mul_one]

omit [DecidableEq A] in
theorem overlap : L.Jᴴ * L.polar = L.root := by
  rw [polar, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact L.gram_root

omit [DecidableEq A] in
theorem overlap_rev : L.polarᴴ * L.J = L.root := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,L.root_herm] using
    congrArg Matrix.conjTranspose L.overlap

omit [DecidableEq A] in
theorem projects : L.P * L.polar = L.polar := by
  rw [polar,← Matrix.mul_assoc,← Matrix.mul_assoc,L.proj]

omit [DecidableEq A] in
theorem polar_iso : L.polarᴴ * L.polar = 1 := by
  calc
    _ = (L.P * L.J * L.root⁻¹)ᴴ * L.polar := rfl
    _ = _ := by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,L.herm,
      Matrix.conjTranspose_nonsing_inv,L.root_herm,Matrix.mul_assoc, Matrix.mul_assoc,L.projects,
      L.overlap,Matrix.nonsing_inv_mul _ L.det]

theorem signal_start : L.signal * L.J = L.polar * L.root := by
  rw [signal,Matrix.sub_mul,Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc L.J,
    L.iso,Matrix.mul_one,add_sub_cancel_right,polar, Matrix.mul_assoc (L.P * L.J),
    Matrix.nonsing_inv_mul _ L.det,Matrix.mul_one]

theorem signal_end : L.signal * L.polar = L.J * L.root := by
  rw [signal,Matrix.sub_mul,Matrix.add_mul, Matrix.one_mul,L.projects,Matrix.mul_assoc,
    L.overlap,add_sub_cancel_left]

theorem plus {x : ℝ} (hx : 0 ≤ x) (Y : Operator d) (e : L.gram * Y = x • Y) :
    L.signal * ((L.J + L.polar) * Y) = Real.sqrt x • ((L.J + L.polar) * Y) := by
  have h : L.root * Y = Real.sqrt x • Y := sqrt_eigen L.positive.posSemidef hx Y e
  rw [← Matrix.mul_assoc,Matrix.mul_add,L.signal_start,L.signal_end,
    Matrix.add_mul, Matrix.mul_assoc,Matrix.mul_assoc,h, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.add_mul, smul_add,add_comm]

theorem minus {x : ℝ} (hx : 0 ≤ x) (Y : Operator d) (e : L.gram * Y = x • Y) :
    L.signal * ((L.J - L.polar) * Y) = -Real.sqrt x • ((L.J - L.polar) * Y) := by
  have h : L.root * Y = Real.sqrt x • Y := sqrt_eigen L.positive.posSemidef hx Y e
  rw [← Matrix.mul_assoc,Matrix.mul_sub,L.signal_start,L.signal_end,
    Matrix.sub_mul, Matrix.mul_assoc,Matrix.mul_assoc,h, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.sub_mul, smul_sub,neg_smul,neg_smul,sub_neg_eq_add]
  abel

theorem oracle_herm (b : Bool) : (L.oracle b)ᴴ = L.oracle b := by
  cases b
  · simp [oracle, L.herm]
  · exact reflect_herm _

theorem oracle_unit (b : Bool) : (L.oracle b)ᴴ * L.oracle b = 1 := by
  rw [L.oracle_herm]
  cases b
  · simp only [oracle, Matrix.sub_mul, Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,L.proj]
    abel
  · exact reflect_square _ L.iso

theorem compressed :
    (fair A Bool)ᴴ * Matrix.blockDiagonal L.oracle * fair A Bool = L.signal := by
  rw [fair_controlled,Fintype.card_bool,Fintype.sum_bool]
  simp only [oracle,reflect,signal,Nat.cast_ofNat]
  module

end Pair

end
end OwfCommit.RowSynthesisPolar
