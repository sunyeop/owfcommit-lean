import OwfCommit.Circuits.RowSynthesis.Mark
import OwfCommit.Circuits.RowSynthesis.Budget

/-! Both finite approximations are clean blocks of coherent sign tests.
In particular their joint success operators are contractions. -/
namespace OwfCommit.RowSynthesisBlock

open Matrix ClassicalInteraction HeavyParentInstrument
open RowSynthesisProbe RowSynthesisMark RowSynthesisBank RowSynthesisPolar
open RowSynthesisCoin RowSynthesisRewind RowSynthesisRecord RowSynthesisFourier
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 600000

variable {A B C Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] {n m d w : ℕ}

omit [DecidableEq A] [DecidableEq B] in
theorem squeeze {S T : Matrix A A ℂ} (h : S ≤ T) (L : Matrix A B ℂ) :
    Lᴴ * S * L ≤ Lᴴ * T * L := by
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same L

omit [DecidableEq A] [DecidableEq C] in
theorem sandwich (M : Matrix A B ℂ) (L : Matrix B C ℂ) (h : Mᴴ * M ≤ 1) :
    (M * L)ᴴ * (M * L) ≤ Lᴴ * L := by
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.one_mul] using squeeze h L

theorem coisometry (K : Matrix A B ℂ) (g : Kᴴ * K = 1) : K * Kᴴ ≤ 1 := by
  apply Matrix.le_iff.mpr
  have p : (1 - K*Kᴴ)ᴴ * (1 - K*Kᴴ) = 1 - K*Kᴴ := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ K,g]
    abel
  exact p ▸ Matrix.posSemidef_conjTranspose_mul_self _

theorem compressed (K : Matrix A B ℂ) (M : Matrix A A ℂ)
    (g : Kᴴ * K = 1) (u : Mᴴ * M = 1) : (Kᴴ * M * K)ᴴ * (Kᴴ * M * K) ≤ 1 := by
  rw [Matrix.mul_assoc]
  refine (sandwich Kᴴ (M*K) ?_).trans ?_
  · rw [Matrix.conjTranspose_conjTranspose]
    exact coisometry K g
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Mᴴ,u,Matrix.one_mul,g]

def circuit (U : Matrix A A ℂ) (K : Matrix A B ℂ) (f : Bits n → Z → Bool) :=
  let T := enter (walk U K) K n Z
  Tᴴ * mark A f * T

omit [DecidableEq B] in
theorem block (U : Matrix A A ℂ) (K : Matrix A B ℂ) (f : Bits n → Z → Bool) :
    circuit U K f = transform U K (mean f) :=
  averaged (walk U K) K _

theorem contract [Nonempty Z] (U : Matrix A A ℂ) (K : Matrix A B ℂ)
    (f : Bits n → Z → Bool) (u : Uᴴ * U = 1) (g : Kᴴ * K = 1) :
    (circuit U K f)ᴴ * circuit U K f ≤ 1 :=
  compressed _ _ (enter_gram (walk_gram U K u g) g) (mark_gram _)

theorem clean_block (L : Pair A d) (n : ℕ) :
    clean L n =
      circuit (Matrix.blockDiagonal L.oracle) (fair A Bool) (@RowSynthesisMark.vote n) * L.J := by
  rw [block, vote_mean]
  rfl

theorem clean_le (L : Pair A d) (n : ℕ) : (clean L n)ᴴ * clean L n ≤ 1 := by
  rw [clean_block]
  exact (sandwich _ _ (contract _ _ _ (block_gram _ L.oracle_unit) fair_gram)).trans_eq L.iso

variable {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d) (c : Coin)
local notation "D" => CHVFullSpaceNode.dim P
local notation "K" => fair (Fin D) (Bits w)

theorem column_block (hn : 0 < n) (y : Bits (w+1)) :
    column P c.η n m y = circuit (oracle P y) K (@testSign n c m) * fourier P y := by
  rw [block, test_mean c hn]
  rfl

theorem column_le (hn : 0 < n) (hm : 0 < m) :
    (∑ y, (column P c.η n m y)ᴴ * column P c.η n m y) ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← RowSynthesisFourier.complete P]
  apply Finset.sum_le_sum
  intro y _
  rw [column_block P c hn]
  exact sandwich _ _ (contract _ _ _ (block_gram _ (twist_unit P y)) fair_gram)

end
end OwfCommit.RowSynthesisBlock
