import OwfCommit.Circuits.RowSynthesis.Weights

/-! Read the row, ticket and workspace tag. Summing these refined
paths exactly recovers the ideal rewind effect when the successful
column is the polar factor. -/
namespace OwfCommit.RowSynthesisObserved

open Matrix ClassicalInteraction HeavyParentInstrument EffectBound
open RowSynthesisSlice RowSynthesisBank RowSynthesisCoin RowSynthesisProjection
open RowSynthesisScale CHVFullSpaceNode
open private OwfCommit.CHVFullSpaceNode.select_gram
  OwfCommit.CHVFullSpaceNode.select_sum from OwfCommit.Extraction.CHV.FullSpaceNode
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (y : Bits (w+1))
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "R" => CHVIdealStrategy.rewind (rows P) c.η c.η_pos c.η_le y
local notation "Y" => Option (Bits w × Bool × Option Q)
local notation "U" => RowSynthesisPolar.Pair.polar (pair P c y)

abbrev Tag := Label w c × Workspace P

def out (a : Tag P c) : Y :=
  match a.1.2.1 with
  | some false => some (a.1.1, binary P a.2, liveControl P a.1.1 a.2)
  | _ => none

def read (M : Matrix (Fin D × L) (Fin D) ℂ) (a : Tag P c) :=
  select P a.2 * slice M a.1

theorem gram (M : Matrix (Fin D × L) (Fin D) ℂ) :
    (∑ a, (read P c M a)ᴴ * read P c M a) = Mᴴ * M := by
  rw [Fintype.sum_prod_type,← bank_slice M,bank_pair]
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = (slice M l)ᴴ * (∑ s : Workspace P, (select P s)ᴴ * select P s) * slice M l := by
      simp only [read,slice_bank,Matrix.conjTranspose_mul,Matrix.mul_assoc,
        Matrix.mul_sum,Matrix.sum_mul]
    _ = _ := by simp only [OwfCommit.CHVFullSpaceNode.select_gram,
      OwfCommit.CHVFullSpaceNode.select_sum,Matrix.mul_one]

theorem distance (M N : Matrix (Fin D × L) (Fin D) ℂ) :
    (∑ a, (read P c M a - read P c N a)ᴴ * (read P c M a - read P c N a)) =
      (M-N)ᴴ * (M-N) := by
  rw [← gram P c (M-N)]
  simp only [read,← Matrix.mul_sub]
  rfl

private def weight (E : Y → Operator D) (h : Bits w) (b : Bool) (s : Workspace P) :=
  let K := (R).instrument.kraus ⟨h,b,s⟩ (0:Fin 1)
  Kᴴ * E ((R).report ⟨h,b,s⟩) * K

private theorem scaled (E : Y → Operator D) (h : Bits w) (b : Bool)
    (i : Fin (c.size (some b))) (s : Workspace P) :
    let a : Tag P c := ((h,⟨some b,i⟩),s)
    (read P c U a)ᴴ * E (out P c a) * read P c U a =
      (share c (some b))^2 • weight P c y E h b s := by
  have obs : out P c ((h,⟨some b,i⟩),s) = (R).report ⟨h,b,s⟩ := by cases b <;> rfl
  dsimp only [read]
  rw [obs,native,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,pow_two]
  rfl

theorem effect (E : Y → Operator D) (_abort : E none = 0) :
    pull R E = ∑ a, (read P c U a)ᴴ * E (out P c a) * read P c U a := by
  let K (a : Σ _ : Bits w, Bool × Workspace P) (i : Fin 1) := (R).instrument.kraus a i
  change (∑ a, ∑ i, (K a i)ᴴ * E ((R).report a) * K a i) = _
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_option]
  have pad : (∑ i : Fin (c.size none), ∑ s : Workspace P,
      (read P c U ((h,⟨none,i⟩),s))ᴴ * E (out P c ((h,⟨none,i⟩),s)) *
        read P c U ((h,⟨none,i⟩),s)) = 0 := by
    simp only [read,padding,Matrix.mul_zero,Finset.sum_const_zero]
  rw [pad,zero_add]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fintype.sum_unique, scaled]
  have norm : (∑ _ : Fin (c.size (some b)), (share c (some b))^2 •
      (∑ s, weight P c y E h b s)) = ∑ s, weight P c y E h b s := by
    rw [← Finset.sum_smul,share_sum,one_smul]
  simp only [Finset.smul_sum] at norm
  exact norm.symm

end
end OwfCommit.RowSynthesisObserved
