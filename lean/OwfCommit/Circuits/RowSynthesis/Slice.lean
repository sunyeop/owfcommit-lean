import OwfCommit.Circuits.RowSynthesis.Projection
import OwfCommit.Circuits.RowSynthesis.Scale
import OwfCommit.Extraction.CHV.BitRefinement

/-! Recover every retained native Kraus row from the normalized,
padded projection. No approximation is made in splitting the rational
coin into ordinary dyadic tickets. -/
namespace OwfCommit.RowSynthesisSlice

open Matrix ClassicalInteraction HeavyParentInstrument
open RowSynthesisCoin RowSynthesisBank RowSynthesisProjection RowSynthesisScale
open CHVFullSpaceNode
open scoped Classical ComplexOrder MatrixOrder
open private OwfCommit.CHVIdealStrategy.stepKraus
  OwfCommit.CHVIdealStrategy.weight from OwfCommit.Extraction.CHV.IdealStrategy
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
   (c : Coin) (y : Bits (w+1))

local notation "R" => CHVFullSpaceNode.rows P
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "N" => (Fintype.card (Bits w) : ℝ)
local notation "K" => rewindNormalization P c.η y

def slice {A B C : Type} (M : Matrix (A × B) C ℂ) (b : B) : Matrix A C ℂ :=
  M.submatrix (fun a => (a,b)) id

@[simp] theorem slice_bank {A B C : Type} (f : B → Matrix A C ℂ) (b : B) :
    slice (bank f) b = f b := rfl

theorem bank_slice {A B C : Type} (M : Matrix (A × B) C ℂ) :
    bank (slice M) = M := rfl

theorem polar_slice (l : L) :
    slice (pair P c y).polar l =
      ((Real.sqrt (N*c.slots))⁻¹ * (Real.sqrt c.mass)⁻¹) •
        (selectRow P c y l * gate P l.1 * K) := by
  change slice (accept P c y * prepare P c *
    (CFC.sqrt ((prepare P c)ᴴ * accept P c y * prepare P c))⁻¹) l = _
  rw [RowSynthesisProjection.gram, normalization (CHVIdealStrategy.coinGram_posDef R c.η c.η_pos c.η_le y)
    c.mass_pos,accept,prepare,fair,controlled,controlled,bank_mul,slice_bank]
  rw [Fintype.card_prod,c.card,Nat.cast_mul]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_smul]
  rw [mul_comm (Real.sqrt c.mass)⁻¹]
  rfl

theorem padding (h : Bits w) (i : Fin (c.size none)) :
    slice (pair P c y).polar (h,⟨none,i⟩) = 0 := by
  rw [polar_slice]
  simp [selectRow,bitRead]

theorem ticket (h : Bits w) (b : Bool) (i : Fin (c.size (some b))) :
    slice (pair P c y).polar (h,⟨some b,i⟩) =
      share c (some b) • (Real.sqrt ((if b then c.η else 1-c.η)/N) •
      (binaryProjector P (xor (CHVIdealStrategy.want y h) b) * gate P h * K)) := by
  rw [polar_slice, factor (by positivity : 0 < N) c b,smul_smul]
  rfl

/-- After the final bit read, refine the original workspace tag. This
also covers invalid reports and incompatible zero-amplitude tags. -/
theorem native (h : Bits w) (b : Bool) (i : Fin (c.size (some b))) (s : Workspace P) :
    select P s * slice (pair P c y).polar (h,⟨some b,i⟩) =
      share c (some b) •
        (rewind P c.η c.η_pos c.η_le y).instrument.kraus ⟨h,b,s⟩ (0:Fin 1) := by
  rw [ticket,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    CHVBitRefinement.fine_binary]
  let a := xor (CHVIdealStrategy.want y h) b
  let r := Real.sqrt ((if b then c.η else 1-c.η)/N)
  change share c (some b) • (r • (((if binary P s = a then select P s else 0) * gate P h) * K)) =
    share c (some b) • ((if binary P s = a then r • (select P s * gate P h) else 0) * K)
  split <;> simp

end
end OwfCommit.RowSynthesisSlice
