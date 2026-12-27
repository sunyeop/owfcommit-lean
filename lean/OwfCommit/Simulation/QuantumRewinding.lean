import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# A trace norm bound for one quantum rewind

The rewind applies a phase of `i` first to the matching subspace and then to the image of the
initialized dilation. If every unit input matches with probability within `δ` of one half,
the output density differs from twice the unnormalized matched density by at most `6δ` in
trace norm.
-/
namespace OwfCommit.QuantumRewinding

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace InnerProduct

noncomputable section

variable {A K : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The phase which multiplies the range of a projection by `i`. -/
def phase (Q : K →L[ℂ] K) : K →L[ℂ] K := 1 + (Complex.I - 1) • Q

omit [CompleteSpace K] in
theorem phase_apply (Q : K →L[ℂ] K) (x : K) : phase Q x = x + (Complex.I - 1) • Q x :=
  rfl

/-- The projection onto the image of the initialized dilation. -/
def rangeProjection (J : A →ₗᵢ[ℂ] K) : K →L[ℂ] K :=
  J.toContinuousLinearMap ∘L J.toContinuousLinearMap†

/-- The matching effect compressed to the space of auxiliary inputs. -/
def compressedEffect (J : A →ₗᵢ[ℂ] K) (P : K →L[ℂ] K) : A →L[ℂ] A :=
  J.toContinuousLinearMap† ∘L P ∘L J.toContinuousLinearMap

/-- First phase the match projection, then phase the image of the dilation. -/
def oneRewind (J : A →ₗᵢ[ℂ] K) (P : K →L[ℂ] K) : A →L[ℂ] K :=
  phase (rangeProjection J) ∘L phase P ∘L J.toContinuousLinearMap

private theorem adjoint_apply_isometry (J : A →ₗᵢ[ℂ] K) (x : A) :
    (J.toContinuousLinearMap†) (J x) = x :=
  congrArg (fun f : A →L[ℂ] A => f x) J.adjoint_comp_self

theorem rangeProjection_isStarProjection (J : A →ₗᵢ[ℂ] K) :
    IsStarProjection (rangeProjection J) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    exact congrArg J (adjoint_apply_isometry J ((J.toContinuousLinearMap†) x))
  · change (rangeProjection J)† = rangeProjection J
    simp [rangeProjection]

theorem compressedEffect_isSelfAdjoint (J : A →ₗᵢ[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : IsSelfAdjoint (compressedEffect J P) := by
  change (compressedEffect J P)† = compressedEffect J P
  have h : P† = P := hP.isSelfAdjoint
  simp [compressedEffect, h, ContinuousLinearMap.comp_assoc]

/-- For unit inputs the Born match probabilities bound the compressed operator norm
with no loss in the error parameter. -/
theorem compressedEffect_error_le (J : A →ₗᵢ[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmatch : ∀ x : A, ‖x‖ = 1 → |‖P (J x)‖ ^ 2 - 1 / 2| ≤ δ) :
    ‖compressedEffect J P - (1 / 2 : ℂ) • 1‖ ≤ δ := by
  let D : A →L[ℂ] A := compressedEffect J P - (1 / 2 : ℂ) • 1
  have hhalf : IsSelfAdjoint ((1 / 2 : ℂ) • (1 : A →L[ℂ] A)) := by
    rw [IsSelfAdjoint, star_smul, star_one]
    congr 1
    simp
  have hD : IsSelfAdjoint D := (compressedEffect_isSelfAdjoint J hP).sub hhalf
  have hborn (x : A) : (⟪(compressedEffect J P) x, x⟫_ℂ).re = ‖P (J x)‖ ^ 2 := by
    have hPself : P† = P := hP.isSelfAdjoint
    have hPid (y : K) : P (P y) = P y :=
      congrArg (fun f : K →L[ℂ] K => f y) hP.isIdempotentElem.eq
    change (⟪(J.toContinuousLinearMap†) (P (J x)), x⟫_ℂ).re = _
    rw [adjoint_inner_left, P.apply_norm_sq_eq_inner_adjoint_left, comp_apply, hPself, hPid]
    rfl
  have hray (x : A) (hx : ‖x‖ = 1) : D.rayleighQuotient x = ‖P (J x)‖ ^ 2 - 1 / 2 := by
    change RCLike.re ⟪D x, x⟫_ℂ / ‖x‖ ^ 2 = _
    change (⟪D x, x⟫_ℂ).re / ‖x‖ ^ 2 = _
    simp only [D, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
      hborn, inner_smul_left, starRingEnd_apply, map_div₀, star_one, map_ofNat, inner_self_eq_norm_sq_to_K,
      hx, one_pow, RCLike.ofReal_one, mul_one, div_one, Complex.div_re, Complex.one_re, Complex.one_im,
      Complex.normSq_ofNat]
    norm_num
  change ‖D‖ ≤ δ
  rw [D.norm_eq_iSup_rayleighQuotient hD.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hδ
  · let c : ℂ := (↑‖x‖ : ℂ)⁻¹
    have hc : c ≠ 0 := by simp [c, hx]
    have hu : ‖c • x‖ = 1 := by
      simp [c, norm_smul, hx]
    rw [← D.rayleigh_smul x hc, hray _ hu]
    exact hmatch _ hu

theorem phase_norm (Q : K →L[ℂ] K) (hQ : IsStarProjection Q) (x : K) :
    ‖phase Q x‖ = ‖x‖ := by
  have hq : Q (Q x) = Q x :=
    congrArg (fun f : K →L[ℂ] K => f x) hQ.isIdempotentElem.eq
  have hself : Q† = Q := hQ.isSelfAdjoint
  have hortho : ⟪x - Q x, Q x⟫_ℂ = 0 := by
    rw [inner_sub_left, ← hq, ← hself, Q.adjoint_inner_right, hself, hq, sub_self]
  have hp : phase Q x = (x - Q x) + Complex.I • Q x := by
    rw [phase_apply]
    module
  have h1 := norm_add_sq (𝕜 := ℂ) (x - Q x) (Complex.I • Q x)
  have h2 := norm_add_sq (𝕜 := ℂ) (x - Q x) (Q x)
  simp only [inner_smul_right, hortho, mul_zero, norm_smul, Complex.norm_I,
    one_mul, sub_add_cancel] at h1 h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hp, h1, h2])

theorem oneRewind_norm (J : A →ₗᵢ[ℂ] K) {P : K →L[ℂ] K} (hP : IsStarProjection P) (x : A) :
    ‖oneRewind J P x‖ = ‖x‖ := by
  change ‖phase (rangeProjection J) (phase P (J x))‖ = _
  rw [phase_norm _ (rangeProjection_isStarProjection J), phase_norm _ hP, J.norm_map]

/-- The two-phase identity as an equality on every auxiliary input. -/
theorem oneRewind_apply (J : A →ₗᵢ[ℂ] K) (P : K →L[ℂ] K) (x : A) :
    oneRewind J P x = (Complex.I - 1) • P (J x) +
      Complex.I • J (x - (2 : ℂ) • compressedEffect J P x) := by
  have hc : (Complex.I - 1) * (Complex.I - 1) = -(2 : ℂ) * Complex.I := by
    calc
      _ = Complex.I * Complex.I - 2 * Complex.I + 1 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  change phase (rangeProjection J) (phase P (J x)) = _
  simp only [phase_apply, rangeProjection, compressedEffect, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_add, map_smul, map_sub, adjoint_apply_isometry]
  rw [smul_add, smul_smul, hc]
  module

/-- The error vector is at most twice the compressed matching-effect error. -/
theorem norm_oneRewind_sub_matched_le (J : A →ₗᵢ[ℂ] K) (P : K →L[ℂ] K)
    {δ : ℝ} (hδ : ‖compressedEffect J P - (1 / 2 : ℂ) • 1‖ ≤ δ) (x : A) :
    ‖oneRewind J P x - (Complex.I - 1) • P (J x)‖ ≤ 2 * δ * ‖x‖ := by
  let D : A →L[ℂ] A := compressedEffect J P - (1 / 2 : ℂ) • 1
  have hx : x - (2 : ℂ) • compressedEffect J P x = -(2 : ℂ) • D x := by
    simp only [D, sub_apply, smul_apply, one_apply_eq_self]
    module
  rw [oneRewind_apply, add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul, J.norm_map, hx,
    norm_smul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left ((D.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hδ (norm_nonneg x))) (by norm_num)).trans_eq (by ring)

section TraceNorm

variable [FiniteDimensional ℂ K]

/-- Trace norm of a finite Hermitian operator, counted with eigenvalue multiplicity. -/
def hermitianTraceNorm {D : K →L[ℂ] K} (hD : D.toLinearMap.IsSymmetric) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ K), |hD.eigenvalues rfl i|

/-- The real trace pairing of an observable with a finite operator. -/
def tracePair (T D : K →L[ℂ] K) : ℝ :=
  (LinearMap.trace ℂ K (T ∘L D).toLinearMap).re

omit [CompleteSpace K] in
theorem exists_traceNorm_witness {D : K →L[ℂ] K} (hD : D.toLinearMap.IsSymmetric) :
    ∃ T : K →L[ℂ] K, ‖T‖ ≤ 1 ∧ tracePair T D = hermitianTraceNorm hD := by
  let b := hD.eigenvectorBasis (n := Module.finrank ℂ K) rfl
  let c (i : Fin (Module.finrank ℂ K)) : ℂ := if hD.eigenvalues rfl i < 0 then -1 else 1
  let T : K →L[ℂ] K := ∑ i, c i • rankOne ℂ (b i) (b i)
  have hc (i : Fin (Module.finrank ℂ K)) : ‖c i‖ = 1 := by
    by_cases hi : hD.eigenvalues rfl i < 0 <;> simp [c, hi]
  have hT (x : K) (i : Fin (Module.finrank ℂ K)) :
      ⟪b i, T x⟫_ℂ = c i * ⟪b i, x⟫_ℂ := by
    have hx : T x = ∑ j, (c j * ⟪b j, x⟫_ℂ) • b j := by
      simp only [T, sum_apply, smul_apply, rankOne_apply, smul_smul]
    rw [hx]
    exact b.orthonormal.inner_right_fintype _ _
  have hnorm (x : K) : ‖T x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← b.sum_sq_norm_inner_right (T x), ← b.sum_sq_norm_inner_right x]
    simp only [hT, norm_mul, hc, one_mul]
  refine ⟨T, opNorm_le_bound _ zero_le_one (by simp [hnorm]), ?_⟩
  rw [tracePair, hermitianTraceNorm, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪b i, T (D (b i))⟫_ℂ).re = |hD.eigenvalues rfl i|
  have hv : D (b i) = (hD.eigenvalues rfl i : ℂ) • b i :=
    hD.apply_eigenvectorBasis rfl i
  rw [hv, map_smul, inner_smul_right, hT, b.inner_eq_ite, ite_eq_left (by simp), mul_one]
  by_cases hi : hD.eigenvalues rfl i < 0
  · simp [c, hi, abs_of_neg hi]
  · simp [c, hi, abs_of_nonneg (le_of_not_gt hi)]

omit [CompleteSpace K] [FiniteDimensional ℂ K] in
theorem abs_expectation_sub_le (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1) (x y : K) :
    |(⟪x, T x⟫_ℂ).re - (⟪y, T y⟫_ℂ).re| ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hcontract (z : K) : ‖T z‖ ≤ ‖z‖ :=
    (T.le_opNorm z).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg z))
  have heq : ⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ = ⟪x - y, T x⟫_ℂ + ⟪y, T (x - y)⟫_ℂ := by
    simp only [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [← Complex.sub_re, heq]
  calc
    _ ≤ ‖⟪x - y, T x⟫_ℂ + ⟪y, T (x - y)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪x - y, T x⟫_ℂ‖ + ‖⟪y, T (x - y)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hcontract _) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hcontract _) (norm_nonneg _)))
    _ = _ := by ring

/-- Difference of two subnormalized pure-state operators. -/
def pureDifference (x y : K) : K →L[ℂ] K := rankOne ℂ x x - rankOne ℂ y y

omit [CompleteSpace K] [FiniteDimensional ℂ K] in
theorem pureDifference_symmetric (x y : K) : (pureDifference x y).toLinearMap.IsSymmetric :=
  (isSymmetric_rankOne_self x).sub (isSymmetric_rankOne_self y)

omit [CompleteSpace K] in
theorem tracePair_pureDifference (T : K →L[ℂ] K) (x y : K) :
    tracePair T (pureDifference x y) = (⟪x, T x⟫_ℂ).re - (⟪y, T y⟫_ℂ).re := by
  simp only [tracePair, pureDifference, comp_sub, comp_rankOne, toLinearMap_sub, map_sub,
    trace_rankOne, Complex.sub_re]

omit [CompleteSpace K] in
theorem traceNorm_pureDifference_le (x y : K) :
    hermitianTraceNorm (pureDifference_symmetric x y) ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  obtain ⟨T, hT, heq⟩ := exists_traceNorm_witness (pureDifference_symmetric x y)
  rw [← heq, tracePair_pureDifference]
  exact (le_abs_self _).trans (abs_expectation_sub_le T hT x y)

private theorem phaseCoeff_mul_star : (Complex.I - 1) * star (Complex.I - 1) = 2 := by
  simp only [star_sub, star_one, Complex.star_def, Complex.conj_I]
  calc
    _ = 1 - Complex.I * Complex.I := by ring
    _ = _ := by rw [Complex.I_mul_I]; norm_num

omit [CompleteSpace K] [FiniteDimensional ℂ K] in
theorem matched_density (v : K) :
    rankOne ℂ ((Complex.I - 1) • v) ((Complex.I - 1) • v) = (2 : ℂ) • rankOne ℂ v v := by
  ext z
  simp only [rankOne_apply, smul_apply, inner_smul_left, smul_smul, starRingEnd_apply]
  rw [mul_comm (star (Complex.I - 1) * _) (Complex.I - 1), ← mul_assoc, phaseCoeff_mul_star]

omit [CompleteSpace A] [FiniteDimensional ℂ K] in
private theorem matched_norm_le (J : A →ₗᵢ[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) (x : A) : ‖(Complex.I - 1) • P (J x)‖ ≤ 2 * ‖x‖ := by
  have hp : ‖P (J x)‖ ≤ ‖x‖ := by
    obtain ⟨U, hU, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hP
    simpa using U.norm_starProjection_apply_le (J x)
  have hs : ‖Complex.I - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by simp; norm_num)
  rw [norm_smul]
  exact mul_le_mul hs hp (norm_nonneg _) (by norm_num)

omit [FiniteDimensional ℂ K] in
/-- Any final contraction test differs by at most `6δ` between the actual output
and the doubled subnormalized matched output. -/
theorem abs_oneRewind_test_sub_matched_le (J : A →ₗᵢ[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) {δ : ℝ} (hδ : ‖compressedEffect J P - (1 / 2 : ℂ) • 1‖ ≤ δ)
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1) {x : A} (hx : ‖x‖ = 1) :
    |(⟪oneRewind J P x, T (oneRewind J P x)⟫_ℂ).re -
      2 * (⟪P (J x), T (P (J x))⟫_ℂ).re| ≤ 6 * δ := by
  have htest : (⟪(Complex.I - 1) • P (J x), T ((Complex.I - 1) • P (J x))⟫_ℂ).re =
      2 * (⟪P (J x), T (P (J x))⟫_ℂ).re := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, starRingEnd_apply,
      mul_comm (star (Complex.I - 1)), phaseCoeff_mul_star]
    simp [Complex.mul_re]
  rw [← htest]
  have hn := oneRewind_norm J hP x
  have hm := matched_norm_le J hP x
  have he := norm_oneRewind_sub_matched_le J P hδ x
  rw [hx] at hn hm he
  refine (abs_expectation_sub_le T hT _ _).trans ?_
  calc
    _ ≤ (1 + 2) * (2 * δ * 1) := mul_le_mul (by linarith only [hn, hm]) he (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The density of the actual output is within trace norm `6δ` of twice the original
matched subnormalized density on every unit purified input. -/
theorem traceNorm_oneRewind_sub_matched_le (J : A →ₗᵢ[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) {δ : ℝ} (hδ : ‖compressedEffect J P - (1 / 2 : ℂ) • 1‖ ≤ δ)
    {x : A} (hx : ‖x‖ = 1) :
    hermitianTraceNorm (pureDifference_symmetric (oneRewind J P x) ((Complex.I - 1) • P (J x))) ≤
      6 * δ := by
  have hn := oneRewind_norm J hP x
  have hm := matched_norm_le J hP x
  have he := norm_oneRewind_sub_matched_le J P hδ x
  rw [hx] at hn hm he
  refine (traceNorm_pureDifference_le _ _).trans ?_
  calc
    _ ≤ (1 + 2) * (2 * δ * 1) := mul_le_mul (by linarith only [hn, hm]) he (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end TraceNorm

end
end OwfCommit.QuantumRewinding
