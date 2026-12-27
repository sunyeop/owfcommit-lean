import OwfCommit.Circuits.RowSynthesis.Weights

/-! An arbitrary channel discarding workspace after the complete
adaptive query preserves the continuation-effect bound. -/
namespace OwfCommit.RowSynthesisRow

open Matrix ClassicalInteraction HeavyParentInstrument EffectBound
open RowSynthesisBlock CHVFullSpaceNode
open private OwfCommit.CHVRetainAncilla.sum_pair from OwfCommit.Extraction.CHV.RetainAncilla
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {w d e : ℕ} {X Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (C : OutputChannel.Channel e d)
local notation "D" => CHVFullSpaceNode.dim P
local notation "J" => initRegister P
local notation "T" => OutputChannel.discard d (workspaceDim P)

def lifted (E : Operator d) := ∑ i, (C.kraus i)ᴴ * E * C.kraus i

theorem lifted_nonneg {E : Operator d} (h : 0 ≤ E) : 0 ≤ lifted C E :=
  (Matrix.posSemidef_sum _ fun i _ =>
    h.posSemidef.conjTranspose_mul_mul_same (C.kraus i)).nonneg

theorem lifted_le {E : Operator d} (h : E ≤ 1) : lifted C E ≤ 1 := by
  rw [← C.complete]
  exact Finset.sum_le_sum (fun i _ => by
    simpa only [Matrix.mul_one] using squeeze h (C.kraus i))

theorem pull_finish (S : Program X D) (E : X → Operator d) :
    pull (finishRow P S) E = Jᴴ * pull S (fun x => lifted T (E x)) * J := by
  let C := T
  let K (a : S.Path) (u : Fin (S.instrument.rank a * C.rank)) :=
    C.kraus (finProdFinEquiv.symm u).2 * S.instrument.kraus a (finProdFinEquiv.symm u).1 * J
  change (∑ a : S.Path, ∑ u, (K a u)ᴴ * E (S.report a) * K a u) = _
  rw [pull,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [show (∑ u, (K a u)ᴴ * E (S.report a) * K a u) = _ from
    OwfCommit.CHVRetainAncilla.sum_pair
      (fun i j => (C.kraus j * S.instrument.kraus a i * J)ᴴ * E (S.report a) *
        (C.kraus j * S.instrument.kraus a i * J))]
  simp only [lifted,C,Matrix.mul_sum,Matrix.sum_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem finish {S U : Program (Option X) D} {ε : ℝ} (h : Near S U ε) :
    Near (finishRow P S) (finishRow P U) ε := by
  intro E hn hp hu
  have eq : lifted T (E none) = 0 := by simp [hn,lifted]
  have b := squeeze (h (fun x => lifted T (E x)) eq
    (fun x => lifted_nonneg T (hp x)) (fun x => lifted_le T (hu x))) J
  rw [pull_finish,pull_finish]
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,initialize_isometry] using b

end
end OwfCommit.RowSynthesisRow
