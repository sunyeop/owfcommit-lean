import OwfCommit.Circuits.RowSynthesis.Coin
import OwfCommit.Circuits.RowSynthesis.Rewind

/-! A finite implementation of the normalized row using a padded
coin register. The projection itself reads only the row and the bit
already returned by the sender. -/
namespace OwfCommit.RowSynthesisProjection

open Matrix ClassicalInteraction HeavyParentInstrument CHVIdealStrategy
open RowSynthesisCoin RowSynthesisBank RowSynthesisPolar RowSynthesisRewind
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
   (c : Coin) (y : Bits (w+1))

local notation "R" => CHVFullSpaceNode.rows P
local notation "D" => CHVFullSpaceNode.dim P
local notation "G" => CHVFullSpaceNode.gate P
local notation "B" => CHVFullSpaceNode.binaryProjector P
local notation "N" => (Fintype.card (Bits w) : ℝ)
abbrev Label (w : ℕ) (c : Coin) := Bits w × c.Ticket
local notation "L" => Label w c

def bitRead (h : Bits w) : Option Bool → Operator D
  | none => 0
  | some b => B (xor (want y h) b)

def selectRow (l : L) := bitRead P y l.1 l.2.1
def row (l : L) := G l.1

def prepare := Matrix.blockDiagonal (row P c) * fair (Fin D) L

def accept := Matrix.blockDiagonal (selectRow P c y)

theorem prepare_iso : (prepare P c)ᴴ * prepare P c = 1 := by
  rw [prepare,Matrix.conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.blockDiagonal _)ᴴ,
    block_gram (row P c) (fun l => CHVFullSpaceNode.gate_gram P l.1), Matrix.one_mul,fair_gram]

theorem accept_herm : (accept P c y)ᴴ = accept P c y := by
  apply block_herm
  rintro ⟨h,t,i⟩
  change (bitRead P y h t)ᴴ = bitRead P y h t
  cases t
  · simp [bitRead]
  · rw [bitRead,CHVFullSpaceNode.binaryProjector,Matrix.diagonal_conjTranspose]
    congr 1
    funext z
    split <;> simp_all

theorem accept_proj : accept P c y * accept P c y = accept P c y := by
  rw [accept,← Matrix.blockDiagonal_mul]
  apply congrArg Matrix.blockDiagonal
  funext ⟨h,t,i⟩
  change bitRead P y h t * bitRead P y h t = bitRead P y h t
  cases t
  · simp [bitRead]
  · exact CHVFullSpaceNode.binary_idempotent P _

theorem coin_sum (h : Bits w) :
    ∑ t : c.Ticket, (G h)ᴴ * bitRead P y h t.1 * G h =
      (c.total : ℝ) • (c.η • (1:Operator D) + (1-2*c.η) • effect R h (want y h)) := by
  rw [Fintype.sum_sigma, Fintype.sum_option,Fintype.sum_bool]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  erw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rw [c.prob_size,c.prob_size]
  simp only [bitRead,Bool.xor_true,Bool.xor_false,Matrix.mul_zero,Matrix.zero_mul, smul_zero,
    zero_add, ← CHVFullSpaceNode.effect_full, Bool.false_eq_true,ite_false,ite_true]
  rw [← effect_add R h (want y h)]
  module

theorem gram :
    (prepare P c)ᴴ * accept P c y * prepare P c = c.mass • coinGram R c.η y := by
  rw [prepare,accept, Matrix.conjTranspose_mul,Matrix.blockDiagonal_conjTranspose,
    Matrix.mul_assoc (fair (Fin D) L)ᴴ, ← Matrix.blockDiagonal_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (fair (Fin D) L)ᴴ, ← Matrix.blockDiagonal_mul,fair_controlled]
  rw [Fintype.sum_prod_type]
  change (Fintype.card L:ℝ)⁻¹ • (∑ h : Bits w, ∑ t : c.Ticket, (G h)ᴴ * bitRead P y h t.1 * G h) = _
  have hp : 0 < N := by positivity
  simp_rw [coin_sum]
  rw [Fintype.card_prod,c.card,Nat.cast_mul,← Finset.smul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,coinGram,meanEffect,Coin.mass]
  simp only [smul_add,smul_smul]
  congr 2 <;> field_simp

def pair : Pair (Fin D × L) D where
  J := prepare P c
  P := accept P c y
  iso := prepare_iso P c
  herm := accept_herm P c y
  proj := accept_proj P c y
  positive := by
    rw [gram]
    exact (coinGram_posDef R c.η c.η_pos c.η_le y).smul c.mass_pos

theorem gap :
    ((pair P c y).gram - (c.mass*c.η) • (1:Operator D)).PosSemidef := by
  change ((prepare P c)ᴴ * accept P c y * prepare P c - _).PosSemidef
  rw [gram,coinGram,smul_add,smul_smul,add_sub_cancel_left]
  exact ((meanEffect_positive R y).smul (show 0 ≤ 1-2*c.η by linarith [c.η_le])).smul c.mass_pos.le

theorem error {n : ℕ} (hn : 0 < n) :
    ‖clean (pair P c y) n - (pair P c y).polar‖ ≤ precision n (c.mass*c.η) :=
  RowSynthesisRewind.error _ hn (mul_pos c.mass_pos c.η_pos) (gap P c y)

end
end OwfCommit.RowSynthesisProjection
