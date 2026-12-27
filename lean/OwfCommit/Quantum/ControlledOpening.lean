import OwfCommit.Opening.OpeningMixture
import Mathlib.Tactic.Ring

/-!
# A controlled test for opposite openings

A controlled unitary acts on a state supported on valid openings of one bit. The signed gap
from measuring the bit is half the transition mass to valid openings of the opposite bit.
This identity persists under mixtures of classical histories.
-/
namespace OwfCommit.ControlledOpening

open Matrix WithLp GraphSoundness
open scoped ComplexOrder InnerProductSpace

noncomputable section

abbrev Vector (d : ℕ) := Fin d → ℂ
private abbrev Register (d : ℕ) := Fin d ⊕ Fin d

private def mass {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2

private def outer {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ := vecMulVec v (star v)

private theorem outer_pos {ι : Type*} [Fintype ι] (v : ι → ℂ) : (outer v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

private theorem trace_outer {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (outer v).trace.re = mass v := by
  rw [outer, trace_vecMulVec, mass]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (toLp 2 v)

private theorem congr_outer {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : ι → ℂ) :
    K * outer v * Kᴴ = outer (K *ᵥ v) := by
  rw [outer, outer, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

private theorem half_pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ((1 / 2 : ℝ) • A).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) :=
    RCLike.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  have he : (1 / 2 : ℝ) • A = ((1 / 2 : ℝ) : ℂ) • A := by
    ext i j : 1
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [he]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (IsSelfAdjoint.smul (.of_nonneg hc) hA.isHermitian)
  intro x
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA.dotProduct_mulVec_nonneg x)

private def blockRow {d : ℕ} (A B : Operator d) : Matrix (Fin d) (Register d) ℂ :=
  Matrix.of fun i => Sum.elim (A i) (B i)

private theorem row_mulVec {d : ℕ} (A B : Operator d) (u v : Vector d) :
    blockRow A B *ᵥ (Sum.elim u v) = A *ᵥ u + B *ᵥ v := by
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, blockRow, of_apply, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply]

private theorem row_gram {d : ℕ} (A B : Operator d) :
    (blockRow A B)ᴴ * blockRow A B = fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B) := by
  ext i j : 1
  cases i <;> cases j <;> rfl

private theorem unitary_left {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Operator d)ᴴ * (U : Operator d) = 1 := Unitary.coe_star_mul_self U

private theorem unitary_right {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Operator d) * (U : Operator d)ᴴ = 1 := Unitary.coe_mul_star_self U

private theorem mass_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (v : Vector d) :
    mass ((U : Operator d) *ᵥ v) = mass v := by
  rw [← trace_outer, ← trace_outer, ← congr_outer]
  rw [trace_mul_cycle, unitary_left, one_mul]

private def undoPlus {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Register d) ℂ := blockRow 1 (U : Operator d)ᴴ

private def undoMinus {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Register d) ℂ := blockRow 1 (-(U : Operator d)ᴴ)

private def effect {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Register d) (Register d) ℂ := (1 / 2 : ℝ) • ((undoPlus U)ᴴ * undoPlus U)

private theorem effect_pos {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) : (effect U).PosSemidef :=
  half_pos (posSemidef_conjTranspose_mul_self _)

private theorem effect_complement_pos {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (1 - effect U).PosSemidef := by
  suffices h : effect U + (1 / 2 : ℝ) • ((undoMinus U)ᴴ * undoMinus U) = 1 by
    rw [← h, add_sub_cancel_left]
    exact half_pos (posSemidef_conjTranspose_mul_self _)
  unfold effect undoPlus undoMinus
  rw [row_gram, row_gram]
  simp only [conjTranspose_one, one_mul, mul_one, conjTranspose_conjTranspose, conjTranspose_neg,
    neg_mul_neg, unitary_right]
  rw [← fromBlocks_one]
  ext i j : 1
  cases i <;> cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply] <;> module

private theorem mass_arms {d : ℕ} (u v : Vector d) : mass (Sum.elim u v) = mass u + mass v := by
  simp only [mass, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]

private theorem trace_half {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (((1 / 2 : ℝ) • A).trace).re = A.trace.re / 2 := by
  rw [trace_smul]
  change RCLike.re ((1 / 2 : ℝ) • A.trace) = A.trace.re / 2
  rw [RCLike.smul_re]
  change (1 / 2 : ℝ) * A.trace.re = _
  ring

private theorem born_outer {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (v : Register d → ℂ) :
    (effect U * ((1 / 2 : ℝ) • outer v)).trace.re = mass (undoPlus U *ᵥ v) / 4 := by
  have hquad : (((undoPlus U)ᴴ * undoPlus U) * outer v).trace =
      (undoPlus U * outer v * (undoPlus U)ᴴ).trace := by
    exact (trace_mul_cycle _ _ _).symm
  rw [effect, Matrix.smul_mul, Matrix.mul_smul, trace_half, trace_half,
    hquad, congr_outer, trace_outer]
  ring

/-- The unitary and original valid opening for one fixed classical history.
The source may be subnormalized, retaining the original branch weight. -/
structure Circuit (P : BitProtocol) (n : ℕ) where
  dim : ℕ
  transcript : Transcript
  bit : Fin dim → Bool
  witness : Fin dim → Message
  origin : Bool
  U : Matrix.unitaryGroup (Fin dim) ℂ
  ψ : Vector dim
  subnormalized : ‖(toLp 2 ψ : OpeningSpace dim)‖ ^ 2 ≤ 1
  supported : ∀ i, (P.verify n transcript (bit i) (witness i) && (bit i == origin)) = false → ψ i = 0

namespace Circuit

variable {P : BitProtocol} {n : ℕ} (C : Circuit P n)

private def coord : Fin (Fintype.card (Register C.dim)) ≃ Register C.dim := (Fintype.equivFin _).symm

private def evolved : Vector C.dim := (C.U : Operator C.dim) *ᵥ C.ψ

private def legal (i : Fin C.dim) : Bool := P.verify n C.transcript (C.bit i) (C.witness i)

private def mask (b : Bool) (i : Fin C.dim) : Bool := C.legal i && (C.bit i == b)

private def sigma : Register C.dim → ℂ := Sum.elim C.ψ C.evolved

private theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp (fun i => A i i)

/-- Prepare the controlled source and test the undo-and-plus continuation. -/
def openingTest : OpeningTest where
  dim := Fintype.card (Register C.dim)
  transcript _ := C.transcript
  bit i := Sum.elim C.bit C.bit (C.coord i)
  witness i := Sum.elim C.witness C.witness (C.coord i)
  state := ((1 / 2 : ℝ) • outer C.sigma).submatrix C.coord C.coord
  effect := (effect C.U).submatrix C.coord C.coord
  state_pos := (half_pos (outer_pos _)).submatrix _
  trace_le_one := by
    rw [trace_submatrix_equiv, trace_half, trace_outer, sigma, mass_arms, evolved, mass_unitary]
    linarith only [show mass C.ψ ≤ 1 from C.subnormalized]
  effect_pos := (effect_pos C.U).submatrix _
  effect_le_one := by
    have h := (effect_complement_pos C.U).submatrix C.coord
    change ((1 : Matrix (Register C.dim) (Register C.dim) ℂ).submatrix C.coord C.coord -
      (effect C.U).submatrix C.coord C.coord).PosSemidef at h
    rwa [submatrix_one_equiv] at h
  classical_state _ _ h := (h rfl).elim
  classical_effect _ _ h := (h rfl).elim

private def clip {d : ℕ} (m : Fin d → Bool) (v : Vector d) : Vector d :=
  fun i => if m i then v i else 0

private def input (b : Bool) : Register C.dim → ℂ :=
  Sum.elim (clip (C.mask b) C.ψ) (clip (C.mask b) C.evolved)

private def validInput : Register C.dim → ℂ :=
  Sum.elim (clip C.legal C.ψ) (clip C.legal C.evolved)

private theorem challengeState_eq (b : Bool) : C.openingTest.challengeState P n b =
    ((if b then (1 / 2 : ℝ) • outer (C.input false) + (1 / 2 : ℝ) • outer (C.input true)
    else (1 / 2 : ℝ) • outer C.validInput).submatrix C.coord C.coord) := by
  ext i j : 1
  let ok : Register C.dim → Bool := Sum.elim C.legal C.legal
  let bit : Register C.dim → Bool := Sum.elim C.bit C.bit
  have hinput (c : Bool) (x : Register C.dim) : C.input c x =
      if ok x && (bit x == c) then C.sigma x else 0 := by
    cases x <;> rfl
  have hvalid (x : Register C.dim) : C.validInput x = if ok x then C.sigma x else 0 := by
    cases x <;> rfl
  have htest (x : Register C.dim) : P.verify n C.transcript (bit x)
      (Sum.elim C.witness C.witness x) = ok x := by cases x <;> rfl
  change (if P.verify n C.transcript (bit (C.coord i)) (Sum.elim C.witness C.witness (C.coord i)) &&
        P.verify n C.transcript (bit (C.coord j)) (Sum.elim C.witness C.witness (C.coord j)) &&
        (!b || (bit (C.coord i) == bit (C.coord j))) then
        ((1 / 2 : ℝ) • outer C.sigma) (C.coord i) (C.coord j) else 0) =
      (if b then (1 / 2 : ℝ) • outer (C.input false) + (1 / 2 : ℝ) • outer (C.input true)
        else (1 / 2 : ℝ) • outer C.validInput) (C.coord i) (C.coord j)
  rw [htest, htest]
  generalize C.coord i = x
  generalize C.coord j = y
  cases b <;> cases hx : ok x <;> cases hy : ok y <;> cases xb : bit x <;> cases yb : bit y <;>
    simp [hx, hy, xb, yb, outer, vecMulVec_apply, hinput, hvalid, Matrix.smul_apply,
      Matrix.add_apply, Pi.star_apply]

private theorem origin_source : clip (C.mask C.origin) C.ψ = C.ψ := by
  funext i
  cases h : C.mask C.origin i
  · exact (show clip (C.mask C.origin) C.ψ i = 0 by simp [clip, h]).trans (C.supported i h).symm
  · simp [clip, h]

private theorem valid_source : clip C.legal C.ψ = C.ψ := by
  funext i
  cases h : C.legal i
  · have hz : C.mask C.origin i = false := by simp [mask, h]
    simp [clip, h, C.supported i hz]
  · simp [clip, h]

private theorem opposite_source : clip (C.mask (!C.origin)) C.ψ = 0 := by
  funext i
  have hdisjoint : C.mask (!C.origin) i = true → C.mask C.origin i = false := by
    unfold mask
    cases C.origin <;> cases C.bit i <;> cases C.legal i <;> decide
  cases ho : C.mask (!C.origin) i
  · simp [clip, ho]
  · simp [clip, ho, C.supported i (hdisjoint ho)]

private theorem valid_split (v : Vector C.dim) :
    clip C.legal v = clip (C.mask C.origin) v + clip (C.mask (!C.origin)) v := by
  funext i
  cases C.origin <;> cases hi : C.bit i <;> cases hv : C.legal i <;>
    simp [clip, mask, hi, hv]

private theorem undo_mass (u v : Vector C.dim) :
    mass (undoPlus C.U *ᵥ Sum.elim u v) = mass ((C.U : Operator C.dim) *ᵥ u + v) := by
  rw [← mass_unitary C.U, undoPlus, row_mulVec, one_mulVec, mulVec_add, mulVec_mulVec,
    unitary_right, one_mulVec]

private theorem score_false : OpeningMixture.score C.openingTest P n false =
    mass (C.evolved + clip C.legal C.evolved) / 4 := by
  unfold OpeningMixture.score
  rw [challengeState_eq]
  change (((effect C.U).submatrix C.coord C.coord *
    ((1 / 2 : ℝ) • outer C.validInput).submatrix C.coord C.coord).trace).re = _
  rw [submatrix_mul_equiv, trace_submatrix_equiv, born_outer, validInput, C.valid_source, C.undo_mass]
  rfl

private theorem score_true : OpeningMixture.score C.openingTest P n true =
    (mass (C.evolved + clip (C.mask C.origin) C.evolved) + mass (clip (C.mask (!C.origin)) C.evolved)) / 4 := by
  unfold OpeningMixture.score
  rw [challengeState_eq]
  change (((effect C.U).submatrix C.coord C.coord *
    ((1 / 2 : ℝ) • outer (C.input false) + (1 / 2 : ℝ) • outer (C.input true)).submatrix
      C.coord C.coord).trace).re = _
  rw [submatrix_mul_equiv, trace_submatrix_equiv, Matrix.mul_add, trace_add, Complex.add_re,
    born_outer, born_outer, input, input, C.undo_mass, C.undo_mass]
  have h₁ := C.origin_source
  have h₂ := C.opposite_source
  cases h : C.origin <;> simp only [h, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢
  all_goals rw [h₁, h₂, mulVec_zero, zero_add]
  all_goals unfold evolved; ring

def coordinateSupport {d : ℕ} (m : Fin d → Bool) : Submodule ℂ (OpeningSpace d) where
  carrier := {x | ∀ i, m i = false → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    change c • x i = 0
    rw [hx i hi, smul_zero]

private theorem coordinate_projection {d : ℕ} (m : Fin d → Bool) (v : Vector d) :
    (coordinateSupport m).starProjection (toLp 2 v) = toLp 2 (clip m v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro i hi
    change clip m v i = 0
    simp [clip, hi]
  · intro w hw
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    change w i * star (v i - clip m v i) = 0
    cases hi : m i
    · rw [show w i = 0 from hw i hi, zero_mul]
    · simp [clip, hi]

theorem coordinate_orthogonal {d : ℕ} (m k : Fin d → Bool)
    (h : ∀ i, k i = true → m i = false) : coordinateSupport k ≤ (coordinateSupport m)ᗮ := by
  intro w hw
  refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  change w i * star (z i) = 0
  cases hi : k i
  · rw [show w i = 0 from hw i hi, zero_mul]
  · rw [show z i = 0 from hz i (h i hi), star_zero, mul_zero]

/-- Orthogonal verified-opening sectors in the workspace after the common unitary. -/
def edgeControl : EdgeControl where
  dim := C.dim
  first := coordinateSupport (C.mask C.origin)
  opposite := coordinateSupport (C.mask (!C.origin))
  orthogonal := by
    apply coordinate_orthogonal
    intro i
    unfold mask
    cases C.origin <;> cases C.bit i <;> cases C.legal i <;> decide
  state := toLp 2 C.evolved

/-- The actual challenge matrix gives the two control-plus probabilities. -/
theorem score_eq (b : Bool) : OpeningMixture.score C.openingTest P n b = C.edgeControl.accept b := by
  cases b
  · rw [score_false, EdgeControl.accept, ChallengeSoundness.controlPlus]
    simp only [edgeControl, Bool.false_eq_true, ite_false]
    erw [coordinate_projection (C.mask C.origin) C.evolved,
      coordinate_projection (C.mask (!C.origin)) C.evolved]
    change mass (C.evolved + clip C.legal C.evolved) / 4 =
      mass ((C.evolved + clip (C.mask C.origin) C.evolved) + clip (C.mask (!C.origin)) C.evolved) / 4
    rw [C.valid_split, add_assoc]
  · rw [score_true, EdgeControl.accept, ChallengeSoundness.controlPlus]
    simp only [edgeControl, ite_true]
    erw [coordinate_projection (C.mask C.origin) C.evolved,
      coordinate_projection (C.mask (!C.origin)) C.evolved]
    rfl

theorem signedGap_eq : C.openingTest.signedGap P n = C.edgeControl.transition / 2 := by
  change OpeningMixture.score C.openingTest P n false - OpeningMixture.score C.openingTest P n true = _
  rw [C.score_eq false, C.score_eq true, C.edgeControl.gap]

end Circuit

/-- Averaging over classical histories retains exactly their original weights. -/
theorem signedGap_mix {P : BitProtocol} {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (circuits : I → Circuit P n) (weight : I → ℝ) (hnonneg : ∀ i, 0 ≤ weight i)
    (hmass : ∑ i, weight i ≤ 1) :
    (OpeningMixture.mix (fun i => (circuits i).openingTest) weight hnonneg hmass).signedGap P n =
      (∑ i, weight i * (circuits i).edgeControl.transition) / 2 := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [OpeningMixture.score_mix, OpeningMixture.score_mix, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, show ∀ i, OpeningMixture.score (circuits i).openingTest P n false -
      OpeningMixture.score (circuits i).openingTest P n true = (circuits i).edgeControl.transition / 2 from
    fun i => (circuits i).signedGap_eq, ← mul_div_assoc, ← Finset.sum_div]

/-- Specialize the edge realization to recorded branches with an explicit controlled unitary. -/
def edgeRealization {P : BitProtocol} {n : ℕ} {T : ChallengeSoundness.Tests} {M : ℕ}
    (hM : 0 < M) (coherent : Fin M → OpeningTest) (recorded : Fin M → Circuit P n)
    (measured : MeasuredRecordLaw M) (hybrid : ℕ → ℝ)
    (hfirst : hybrid 0 = T.joint) (hlast : hybrid M = measured.jointMass P n)
    (hcoherent : ∀ i, (coherent i).signedGap P n = hybrid i - hybrid (i.val + 1))
    (htransition : ∀ i, measured.conflictMass P n i ≤ (recorded i).edgeControl.transition) :
    EdgeRealization P n T M (OpeningMixture.selectedTest hM coherent (fun i => (recorded i).openingTest)) :=
  OpeningMixture.edgeRealization hM coherent (fun i => (recorded i).openingTest) measured hybrid
    hfirst hlast hcoherent (fun i => (recorded i).edgeControl) (fun i => (recorded i).score_eq) htransition

end
end OwfCommit.ControlledOpening
