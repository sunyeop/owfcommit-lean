import OwfCommit.Circuits.RowSynthesis.Observed

/-! Full-space response with a finite majority test. The workspace
remains in the output register until the adaptive row is finished. -/
namespace OwfCommit.RowSynthesisRespond

open Matrix ClassicalInteraction HeavyParentInstrument EffectBound
open RowSynthesisTrial RowSynthesisBlock RowSynthesisBank RowSynthesisCoin
open RowSynthesisProjection RowSynthesisObserved RowSynthesisBudget
open RowSynthesisRewind CHVFullSpaceNode
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (r : ℕ) (y : Bits (w+1))
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => pair P c y
local notation "N" => probes c r
local notation "V" => clean L N
local notation "U" => RowSynthesisPolar.Pair.polar L

def failure :=
  spill (Matrix.blockDiagonal (L).oracle) (fair _ Bool) (@RowSynthesisMark.vote N) (L).J

theorem complete :
    (∑ a, (read P c V a)ᴴ * read P c V a) + (failure P c r y)ᴴ * failure P c r y = 1 := by
  rw [RowSynthesisObserved.gram,clean_block,failure,combined _ _ _
    (block_gram _ (L).oracle_unit) fair_gram,(L).iso]

def respond : Program (Option (Bits w × Bool × Option Q)) D :=
  trial (read P c V) (out P c) (failure P c r y) (fun h => h.1.1.1.1) (complete P c r y)

theorem error (hr : 0 < r) :
    (∑ a, (read P c U a - read P c V a)ᴴ * (read P c U a - read P c V a)) ≤
      ((r:ℝ)⁻¹)^2 • (1:Operator D) := by
  rw [distance,← neg_sub V U,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have h := RowSynthesisRewind.error_gram L (probes_pos c hr)
    (mul_pos c.mass_pos c.η_pos) (gap P c y)
  apply h.trans
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  have hp : 0 ≤ precision N (c.mass*c.η) := by
    have := c.mass_pos
    have := c.η_pos
    unfold precision
    positivity
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr
    (pow_le_pow_left₀ hp (enough_rewind c hr) 2))

theorem near (hr : 0 < r) :
    Near (CHVIdealStrategy.rewind (rows P) c.η c.η_pos c.η_le y) (respond P c r y)
      (2*(r:ℝ)⁻¹) :=
  RowSynthesisWeights.near (by positivity) _ (read P c U) (read P c V) (out P c) _ _
    (complete P c r y) (effect P c y) (error P c r y hr)

end
end OwfCommit.RowSynthesisRespond
