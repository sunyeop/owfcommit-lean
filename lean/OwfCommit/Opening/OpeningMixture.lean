import OwfCommit.Arguments.Soundness.GraphSoundness

/-!
# Block diagonal mixtures of opening tests

The score of a mixture is the weighted sum of the individual scores for either measurement
choice. Selecting a uniform padded edge gives the coherent test weight `1/4` and the recorded
test weight `3/4`.
-/
namespace OwfCommit.OpeningMixture

open Matrix GraphSoundness
open scoped ComplexOrder

noncomputable section

/-- Born weight of the continuation effect after the opening challenge. -/
def score (test : OpeningTest) (P : BitProtocol) (n : ℕ) (measureBit : Bool) : ℝ :=
  (test.effect * test.challengeState P n measureBit).trace.re

private theorem blockDiagonal_pos {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (A : ∀ i, Operator (d i)) (hA : ∀ i, (A i).PosSemidef) : (blockDiagonal' A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal'_iff.mpr fun i => (hA i).isHermitian)
  intro x
  have hvec (i : I) (j : Fin (d i)) : (blockDiagonal' A *ᵥ x) ⟨i, j⟩ =
      (A i *ᵥ fun k => x ⟨i, k⟩) j := by
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i]
    · simp only [blockDiagonal'_apply_eq]
    · intro k hk
      simp only [blockDiagonal'_apply_ne A _ _ hk.symm, zero_mul, Finset.sum_const_zero]
  unfold dotProduct
  rw [Fintype.sum_sigma]
  apply Finset.sum_nonneg
  intro i _
  simpa only [dotProduct, Pi.star_apply, hvec] using
    (hA i).dotProduct_mulVec_nonneg (fun j => x ⟨i, j⟩)

private theorem psd_weight {d : ℕ} {A : Operator d} (hA : A.PosSemidef) {w : ℝ} (hw : 0 ≤ w) :
    ((w : ℂ) • A).PosSemidef := by
  have hc : (0 : ℂ) ≤ (w : ℂ) := RCLike.nonneg_iff.mpr ⟨by simpa using hw, by simp⟩
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (IsSelfAdjoint.smul (.of_nonneg hc) hA.isHermitian)
  intro x
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA.dotProduct_mulVec_nonneg x)

private abbrev Index {I : Type*} (tests : I → OpeningTest) := Σ i, Fin (tests i).dim

private def coords {I : Type*} [Fintype I] (tests : I → OpeningTest) :
    Fin (Fintype.card (Index tests)) ≃ Index tests := (Fintype.equivFin _).symm

private theorem trace_submatrix_equiv {F G : Type*} [Fintype F] [Fintype G]
    (e : F ≃ G) (A : Matrix G G ℂ) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp (fun i => A i i)

private theorem real_trace_weight {d : ℕ} (A : Operator d) (w : ℝ) :
    (((w : ℂ) • A).trace).re = w * A.trace.re := by
  simp only [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Record a finite classical choice in an orthogonal selector register. Each
branch keeps its own transcript, opening labels and continuation effect. -/
def mix (tests : I → OpeningTest) (weight : I → ℝ) (hnonneg : ∀ i, 0 ≤ weight i)
    (hmass : ∑ i, weight i ≤ 1) : OpeningTest where
  dim := Fintype.card (Index tests)
  transcript j := (tests (coords tests j).1).transcript (coords tests j).2
  bit j := (tests (coords tests j).1).bit (coords tests j).2
  witness j := (tests (coords tests j).1).witness (coords tests j).2
  state := (blockDiagonal' fun i => (weight i : ℂ) • (tests i).state).submatrix
    (coords tests) (coords tests)
  effect := (blockDiagonal' fun i => (tests i).effect).submatrix (coords tests) (coords tests)
  state_pos := (blockDiagonal_pos _ fun i => psd_weight (tests i).state_pos (hnonneg i)).submatrix _
  trace_le_one := by
    rw [trace_submatrix_equiv, trace_blockDiagonal', Complex.re_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hmass
    simpa only [real_trace_weight, mul_one] using
      mul_le_mul_of_nonneg_left (tests i).trace_le_one (hnonneg i)
  effect_pos := (blockDiagonal_pos _ fun i => (tests i).effect_pos).submatrix _
  effect_le_one := by
    have h := (blockDiagonal_pos (fun i => 1 - (tests i).effect)
      (fun i => (tests i).effect_le_one)).submatrix (coords tests)
    have hb : blockDiagonal' (fun i => 1 - (tests i).effect) =
        1 - blockDiagonal' (fun i => (tests i).effect) := by
      rw [← blockDiagonal'_one, ← blockDiagonal'_sub]; rfl
    rw [hb] at h
    change ((1 : Matrix (Index tests) (Index tests) ℂ).submatrix (coords tests) (coords tests) -
      (blockDiagonal' fun i => (tests i).effect).submatrix (coords tests) (coords tests)).PosSemidef at h
    rw [submatrix_one_equiv] at h
    exact h
  classical_state j k h := by
    change blockDiagonal' (fun i => (weight i : ℂ) • (tests i).state)
      (coords tests j) (coords tests k) = 0
    generalize coords tests j = x at h ⊢
    generalize coords tests k = y at h ⊢
    obtain ⟨a, u⟩ := x
    obtain ⟨b, v⟩ := y
    by_cases hab : a = b
    · subst b
      rw [blockDiagonal'_apply_eq, Matrix.smul_apply, (tests a).classical_state _ _ h, smul_zero]
    · exact blockDiagonal'_apply_ne _ _ _ hab
  classical_effect j k h := by
    change blockDiagonal' (fun i => (tests i).effect) (coords tests j) (coords tests k) = 0
    generalize coords tests j = x at h ⊢
    generalize coords tests k = y at h ⊢
    obtain ⟨a, u⟩ := x
    obtain ⟨b, v⟩ := y
    by_cases hab : a = b
    · subst b
      rw [blockDiagonal'_apply_eq, (tests a).classical_effect _ _ h]
    · exact blockDiagonal'_apply_ne _ _ _ hab

private theorem challengeState_mix (tests : I → OpeningTest) (weight : I → ℝ)
    (hnonneg : ∀ i, 0 ≤ weight i) (hmass : ∑ i, weight i ≤ 1)
    (P : BitProtocol) (n : ℕ) (b : Bool) :
    (mix tests weight hnonneg hmass).challengeState P n b =
    (blockDiagonal' fun i => (weight i : ℂ) • (tests i).challengeState P n b).submatrix
      (coords tests) (coords tests) := by
  ext j k : 1
  suffices h : ∀ x y : Index tests,
      (if P.verify n ((tests x.1).transcript x.2) ((tests x.1).bit x.2) ((tests x.1).witness x.2) &&
          P.verify n ((tests y.1).transcript y.2) ((tests y.1).bit y.2) ((tests y.1).witness y.2) &&
          (!b || ((tests x.1).bit x.2 == (tests y.1).bit y.2)) then
          blockDiagonal' (fun i => (weight i : ℂ) • (tests i).state) x y else 0) =
        blockDiagonal' (fun i => (weight i : ℂ) • (tests i).challengeState P n b) x y from
    h (coords tests j) (coords tests k)
  intro x y
  obtain ⟨a, u⟩ := x
  obtain ⟨a', v⟩ := y
  by_cases h : a = a'
  · subst a'
    simp only [blockDiagonal'_apply_eq, Matrix.smul_apply, OpeningTest.challengeState]
    split <;> simp_all
  · simp only [blockDiagonal'_apply_ne _ _ _ h, ite_self]

/-- The score is an unconditioned weighted sum, including the weight of
unsuccessful verification and any abort already removed inside a branch. -/
theorem score_mix (tests : I → OpeningTest) (weight : I → ℝ)
    (hnonneg : ∀ i, 0 ≤ weight i) (hmass : ∑ i, weight i ≤ 1)
    (P : BitProtocol) (n : ℕ) (b : Bool) :
    score (mix tests weight hnonneg hmass) P n b = ∑ i, weight i * score (tests i) P n b := by
  unfold score
  rw [challengeState_mix]
  change (((blockDiagonal' fun i => (tests i).effect).submatrix (coords tests) (coords tests) *
    (blockDiagonal' fun i => (weight i : ℂ) • (tests i).challengeState P n b).submatrix
      (coords tests) (coords tests)).trace).re = _
  rw [submatrix_mul_equiv, trace_submatrix_equiv, ← blockDiagonal'_mul, trace_blockDiagonal',
    Complex.re_sum]
  simp only [Matrix.mul_smul, real_trace_weight]

private def branch {M : ℕ} (coherent recorded : Fin M → OpeningTest)
    (s : Bool × Fin M) : OpeningTest := if s.1 then recorded s.2 else coherent s.2

private def prob {M : ℕ} (s : Bool × Fin M) : ℝ := (if s.1 then 3 / 4 else 1 / 4) / M

private theorem prob_nonneg {M : ℕ} (s : Bool × Fin M) : 0 ≤ prob s := by
  unfold prob
  split <;> positivity

private theorem prob_mass {M : ℕ} (hM : 0 < M) : (∑ s : Bool × Fin M, prob s) ≤ 1 := by
  apply le_of_eq
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [prob, Bool.coe_false, ite_false, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

/-- Select a uniform padded edge. Select the coherent branch with probability
`1/4` and the recorded branch with probability `3/4`. -/
def selectedTest {M : ℕ} (hM : 0 < M) (coherent recorded : Fin M → OpeningTest) : OpeningTest :=
  mix (branch coherent recorded) prob prob_nonneg (prob_mass hM)

theorem score_selectedTest {M : ℕ} (hM : 0 < M) (coherent recorded : Fin M → OpeningTest)
    (P : BitProtocol) (n : ℕ) (b : Bool) :
    score (selectedTest hM coherent recorded) P n b =
      (1 / 4) * ((∑ i, score (coherent i) P n b) / M) +
      (3 / 4) * ((∑ i, score (recorded i) P n b) / M) := by
  rw [selectedTest, score_mix, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [branch, prob, Bool.coe_false, ite_false, ite_true, ← Finset.mul_sum]
  ring

/-- Build the mixed test's edge realization from the two circuit branches.
The branch-specific equations identify their scores with the corresponding
hybrid difference and control-arm Born weights. -/
def edgeRealization {P : BitProtocol} {n : ℕ} {T : ChallengeSoundness.Tests} {M : ℕ}
    (hM : 0 < M) (coherent recorded : Fin M → OpeningTest) (measured : MeasuredRecordLaw M)
    (hybrid : ℕ → ℝ) (hfirst : hybrid 0 = T.joint) (hlast : hybrid M = measured.jointMass P n)
    (hcoherent : ∀ i, (coherent i).signedGap P n = hybrid i - hybrid (i.val + 1))
    (control : Fin M → EdgeControl) (hcontrol : ∀ i b, score (recorded i) P n b = (control i).accept b)
    (htransition : ∀ i, measured.conflictMass P n i ≤ (control i).transition) :
    EdgeRealization P n T M (selectedTest hM coherent recorded) where
  positiveSlots := hM
  measured := measured
  hybrid := hybrid
  first := hfirst
  last := hlast
  coherent i := score (coherent i) P n
  coherentGap := hcoherent
  control := control
  transition := htransition
  born b := by
    change score (selectedTest hM coherent recorded) P n b = _
    simp only [score_selectedTest, hcontrol]

end
end OwfCommit.OpeningMixture
