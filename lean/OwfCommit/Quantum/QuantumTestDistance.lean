import OwfCommit.Model.CommitmentGames
import Mathlib.Tactic.Linarith

/-! Trace distance is attained by the projective test on the positive
eigenspace of the normalized state difference. -/

namespace OwfCommit.ReceiverViews

open Matrix
open scoped ENNReal ComplexOrder

noncomputable section

variable (v : ReceiverViews)

/-- Difference in acceptance probabilities when the same effect tests both states. -/
def effectGap (T : Operator v.dim) : ℝ :=
  (T * (v.state false - v.state true)).trace.re

theorem effectGap_eq_acceptanceDifference (T : Operator v.dim) : v.effectGap T =
    (T * v.state false).trace.re - (T * v.state true).trace.re := by
  rw [effectGap, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private theorem deltaHermitian : (v.state false - v.state true).IsHermitian :=
  (v.positive false).isHermitian.sub (v.positive true).isHermitian

private def eigenvalue : Fin v.dim → ℝ := v.deltaHermitian.eigenvalues

private def spectralChange : Operator v.dim ≃⋆ₐ[ℂ] Operator v.dim :=
  Unitary.conjStarAlgAut ℂ _ v.deltaHermitian.eigenvectorUnitary

private theorem conjugation_pos {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {A : Operator d} (hA : A.PosSemidef) :
    (Unitary.conjStarAlgAut ℂ _ U A).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact hA.mul_mul_conjTranspose_same (U : Operator d)

private theorem trace_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (A : Operator d) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

private theorem gap_in_eigenbasis (T : Operator v.dim) :
    v.effectGap T = ∑ i, ((v.spectralChange.symm T) i i).re * v.eigenvalue i := by
  have hd : v.spectralChange.symm (v.state false - v.state true) =
      Matrix.diagonal (Complex.ofReal ∘ v.eigenvalue) := by
    rw [spectralChange, Unitary.conjStarAlgAut_symm]
    exact v.deltaHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have htrace (A : Operator v.dim) : (v.spectralChange.symm A).trace = A.trace := by
    rw [spectralChange, Unitary.conjStarAlgAut_symm, trace_conjugation]
  calc
    v.effectGap T = (v.spectralChange.symm (T * (v.state false - v.state true))).trace.re :=
      congrArg Complex.re (htrace _).symm
    _ = _ := by
      rw [map_mul, hd]
      simp [Matrix.trace, Complex.re_sum, Complex.mul_re]

private theorem eigenvalues_sum_zero : ∑ i, v.eigenvalue i = 0 := by
  have h := v.deltaHermitian.trace_eq_sum_eigenvalues
  change (v.state false - v.state true).trace = ∑ i, Complex.ofReal (v.eigenvalue i) at h
  simpa only [Matrix.trace_sub, v.normalized, sub_self, Complex.zero_re,
    Complex.re_sum, Complex.ofReal_re] using (congrArg Complex.re h).symm

private theorem positive_eigenvalues_sum :
    ∑ i, max (v.eigenvalue i) 0 = (∑ i, |v.eigenvalue i|) / 2 := by
  have h (x : ℝ) : max x 0 = (|x| + x) / 2 := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · have hneg := le_of_not_ge hx
      rw [max_eq_right hneg, abs_of_nonpos hneg]
      ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, v.eigenvalues_sum_zero, add_zero]

private def mask (i : Fin v.dim) : ℂ := if 0 < v.eigenvalue i then 1 else 0

private def positiveProjector : Operator v.dim := v.spectralChange (Matrix.diagonal v.mask)

private theorem positiveProjector_pos : v.positiveProjector.PosSemidef := by
  apply conjugation_pos
  apply Matrix.PosSemidef.diagonal
  intro i
  unfold mask
  split <;> simp

private theorem positiveProjector_le_one : (1 - v.positiveProjector).PosSemidef := by
  unfold positiveProjector
  have heq : 1 - v.spectralChange (Matrix.diagonal v.mask) =
      v.spectralChange (1 - Matrix.diagonal v.mask) := by rw [map_sub, map_one]
  rw [heq]
  apply conjugation_pos
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (1 : ℂ) - v.mask i
  unfold mask
  split <;> simp

private theorem positiveProjector_sq : v.positiveProjector * v.positiveProjector = v.positiveProjector := by
  unfold positiveProjector
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  unfold mask
  split <;> simp

private theorem positiveProjector_gap :
    v.effectGap v.positiveProjector = (∑ i, |v.eigenvalue i|) / 2 := by
  rw [v.gap_in_eigenbasis, positiveProjector, v.spectralChange.symm_apply_apply,
    ← v.positive_eigenvalues_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_apply_eq]
  unfold mask
  by_cases hi : 0 < v.eigenvalue i
  · simp [hi, max_eq_left hi.le]
  · simp [hi, max_eq_right (le_of_not_gt hi)]

/-- A projective two-outcome measurement achieves the trace distance with
the sign fixed by the order of the two views. -/
theorem exists_effect_traceDistance : ∃ T : Operator v.dim,
    T.PosSemidef ∧ (1 - T).PosSemidef ∧ T * T = T ∧
    v.traceDistance = ENNReal.ofReal (v.effectGap T) := by
  refine ⟨v.positiveProjector, v.positiveProjector_pos, v.positiveProjector_le_one,
    v.positiveProjector_sq, ?_⟩
  rw [v.positiveProjector_gap]
  rfl

/-- A common upper bound for every effect's absolute gap bounds the trace distance. -/
theorem traceDistance_le_of_all_effects {ε : ℝ≥0∞}
    (h : ∀ T : Operator v.dim, T.PosSemidef → (1 - T).PosSemidef →
      ENNReal.ofReal |v.effectGap T| ≤ ε) : v.traceDistance ≤ ε := by
  obtain ⟨T, hT, hTc, _, hgap⟩ := v.exists_effect_traceDistance
  rw [hgap]
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (h T hT hTc)

private theorem effectGap_upper (T : Operator v.dim) (hT : T.PosSemidef)
    (hTc : (1 - T).PosSemidef) : v.effectGap T ≤ (∑ i, |v.eigenvalue i|) / 2 := by
  let changeBasis := v.spectralChange.symm
  have hpos {A : Operator v.dim} (hA : A.PosSemidef) : (changeBasis A).PosSemidef := by
    dsimp only [changeBasis]
    rw [spectralChange, Unitary.conjStarAlgAut_symm]
    exact conjugation_pos _ hA
  have hc : (1 - changeBasis T).PosSemidef := by
    have hm : changeBasis (1 - T) = 1 - changeBasis T := by rw [map_sub, map_one]
    rw [← hm]
    exact hpos hTc
  rw [v.gap_in_eigenbasis, ← v.positive_eigenvalues_sum]
  apply Finset.sum_le_sum
  intro i _
  let w := (changeBasis T i i).re
  have hw0 : 0 ≤ w := (Complex.nonneg_iff.mp ((hpos hT).diag_nonneg (i := i))).1
  have hw1 : w ≤ 1 := by
    have hi := (Complex.nonneg_iff.mp (hc.diag_nonneg (i := i))).1
    simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      sub_nonneg, w] using hi
  change w * v.eigenvalue i ≤ max (v.eigenvalue i) 0
  by_cases h : 0 ≤ v.eigenvalue i
  · rw [max_eq_left h]
    exact mul_le_of_le_one_left h hw1
  · have hn := le_of_not_ge h
    rw [max_eq_right hn]
    exact mul_nonpos_of_nonneg_of_nonpos hw0 hn

/-- No effect can attain a greater absolute probability gap. -/
theorem effectGap_abs_le_traceDistance (T : Operator v.dim) (hT : T.PosSemidef)
    (hTc : (1 - T).PosSemidef) : ENNReal.ofReal |v.effectGap T| ≤ v.traceDistance := by
  have hneg : v.effectGap (1 - T) = -v.effectGap T := by
    simp only [effectGap, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, v.normalized, sub_self,
      zero_sub, Complex.neg_re]
  have hu := v.effectGap_upper T hT hTc
  have hl := v.effectGap_upper (1 - T) hTc (by simpa using hT)
  rw [hneg] at hl
  change ENNReal.ofReal |v.effectGap T| ≤ ENNReal.ofReal ((∑ i, |v.eigenvalue i|) / 2)
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith only [hl], hu⟩)

end

end OwfCommit.ReceiverViews
