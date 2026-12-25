import V19EmitProofWeights

/-! Finite Record program. Every retained and every rejected branch
is written using only the coherent probes and their sign controls. -/
namespace OwfCommit.V19EmitProofCapture

open Matrix ClassicalInteraction V19HeavyParentInstrument V19PropagateProof
open V19EmitProofTrial V19EmitProofBlock V19EmitProofBank V19EmitProofCoin
open V19EmitProofFourier V19EmitProofRecord V19EmitProofBudget V19EmitProofMark
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (r : ℕ) (hr : 0 < r)
local notation "D" => V19CHVFullSpaceNode.dim P
local notation "K" => fair (Fin D) (Bits w)
local notation "N" => probes c r
local notation "M" => grid c r
local notation "V" => column P c.η N M
local notation "U" => ideal P c.η c.η_pos c.η_le

def failure := bank fun y =>
  spill (oracle P y) K (@testSign N c M) (fourier P y)

include hr in
theorem complete :
    (∑ y, (V y)ᴴ * V y) + (failure P c r)ᴴ * failure P c r = 1 := by
  rw [failure, bank_pair,← Finset.sum_add_distrib,← V19EmitProofFourier.complete P]
  have : NeZero M := ⟨((probes_pos c hr).trans_le (grid_lo c)).ne'⟩
  apply Finset.sum_congr rfl
  intro y _
  rw [column_block P c (probes_pos c hr)]
  exact combined _ _ _ (block_gram _ (twist_unit P y)) fair_gram _

def capture (hr : 0 < r) : Program (Option (Bits (w+1))) D :=
  trial V some (failure P c r) (fun h => h.1.1.1.1) (complete P c r hr)

theorem effect (E : Option (Bits (w+1)) → Operator D) (abort : E none = 0) :
    pull (V19CHVFullSpaceNode.record P c.η c.η_pos c.η_le) E =
      ∑ y, (U y)ᴴ * E (some y) * U y := by
  let T := V19CHVFullSpaceNode.record P c.η c.η_pos c.η_le
  let S (a : Option (Bits (w+1))) (i : Fin 1) := T.instrument.kraus a i
  change (∑ a, ∑ i, (S a i)ᴴ * E a * S a i) = _
  simp only [Fintype.sum_option,Fintype.sum_unique,abort,Matrix.mul_zero,Matrix.zero_mul,zero_add]
  rfl

include hr in
theorem error :
    (∑ y, (U y-V y)ᴴ * (U y-V y)) ≤ ((r:ℝ)⁻¹)^2 • (1:Operator D) := by
  have h := aggregate P c.η_pos c.η_le (probes_pos c hr) ((probes_pos c hr).trans_le (grid_lo c))
  have e (A B : Operator D) : (A-B)ᴴ * (A-B) = (B-A)ᴴ * (B-A) := by
    rw [← neg_sub B A,Matrix.conjTranspose_neg,neg_mul_neg]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => e (U i) (V i)))) (h.trans ?_)
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (enough_record c hr))

theorem near (hr : 0 < r) :
    Near (V19CHVFullSpaceNode.record P c.η c.η_pos c.η_le) (capture P c r hr)
      (2*(r:ℝ)⁻¹) :=
  V19EmitProofWeights.near (by positivity) _ U V some _ _ (complete P c r hr)
    (effect P c) (error P c r hr)

end
end OwfCommit.V19EmitProofCapture
