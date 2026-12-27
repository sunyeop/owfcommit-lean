import OwfCommit.Quantum.OutputChannel
import OwfCommit.Simulation.QuantumRewinding
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The verifier's two-phase rewind circuit

The simulator initializes a private work register, runs the dilation through
the challenge, phases the matching basis states, undoes the dilation, phases
the zero workspace, and runs the dilation again. The response channel then
processes the resulting private state. Each matrix in this program acts by
the identity on any external reference.
-/

namespace OwfCommit.RewindCircuit

open ClassicalInteraction Matrix OutputChannel
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

noncomputable section

abbrev Rect (d e : ℕ) := Matrix (Fin e) (Fin d) ℂ

/-- A rectangular private gate tensored with the identity on a reference. -/
def extend {d e : ℕ} (r : ℕ) (A : Rect d e) : Rect (d * r) (e * r) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ (1 : Operator r))

theorem extend_mul {a b c : ℕ} (r : ℕ) (A : Rect b c) (B : Rect a b) :
    extend r (A * B) = extend r A * extend r B := by
  rw [extend, extend, extend, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem extend_adjoint {d e : ℕ} (r : ℕ) (A : Rect d e) :
    extend r Aᴴ = (extend r A)ᴴ := by
  rw [extend, extend, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

@[simp] theorem extend_one (d r : ℕ) : extend r (1 : Operator d) = 1 := by
  rw [extend, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private def extendLinear (d e r : ℕ) : Rect d e →ₗ[ℂ] Rect (d * r) (e * r) :=
  (Matrix.reindexLinearEquiv ℂ ℂ finProdFinEquiv finProdFinEquiv).toLinearMap.comp
    (Matrix.kroneckerBilinear.flip (1 : Operator r))

private theorem extend_def {d e : ℕ} (r : ℕ) (A : Rect d e) :
    extend r A = extendLinear d e r A := rfl

private theorem extend_sum {d e : ℕ} {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → Rect d e) :
    extend r (∑ j ∈ s, f j) = ∑ j ∈ s, extend r (f j) :=
  map_sum (extendLinear d e r) f s

private theorem extend_pos {d r : ℕ} {T : Operator d} (hT : T.PosSemidef) :
    (extend r T).PosSemidef :=
  (hT.kronecker Matrix.PosSemidef.one).submatrix _

private def liftChannel {d e : ℕ} (r : ℕ) (C : Channel d e) : Channel (d*r) (e*r) where
  rank := C.rank
  kraus j := extend r (C.kraus j)
  complete := by
    simp only [← extend_adjoint, ← extend_mul, ← extend_sum, C.complete, extend_one]

def clm {d e : ℕ} (A : Rect d e) : OpeningSpace d →L[ℂ] OpeningSpace e :=
  A.toEuclideanLin.toContinuousLinearMap

private theorem clm_injective {d e : ℕ} :
    Function.Injective (clm : Rect d e → (OpeningSpace d →L[ℂ] OpeningSpace e)) :=
  fun _ _ h => Matrix.toEuclideanLin.injective (congrArg ContinuousLinearMap.toLinearMap h)

theorem clm_mul {d e f : ℕ} (A : Rect e f) (B : Rect d e) :
    clm (A * B) = (clm A).comp (clm B) := by
  apply ContinuousLinearMap.ext
  intro x
  change WithLp.toLp 2 ((A * B) *ᵥ WithLp.ofLp x) =
    WithLp.toLp 2 (A *ᵥ (B *ᵥ WithLp.ofLp x))
  rw [Matrix.mulVec_mulVec]

theorem clm_adjoint {d e : ℕ} (A : Rect d e) :
    clm Aᴴ = (clm A).adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun f : OpeningSpace e →ₗ[ℂ] OpeningSpace d => f x)
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)

@[simp] theorem clm_one (d : ℕ) : clm (1 : Operator d) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change WithLp.toLp 2 ((1 : Operator d) *ᵥ WithLp.ofLp x) = x
  simp

private theorem clm_add {d e : ℕ} (A B : Rect d e) :
    clm (A + B) = clm A + clm B := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun f : OpeningSpace d →ₗ[ℂ] OpeningSpace e => f x)
    (map_add Matrix.toEuclideanLin A B)

private theorem clm_smul {d e : ℕ} (z : ℂ) (A : Rect d e) :
    clm (z • A) = z • clm A := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun f : OpeningSpace d →ₗ[ℂ] OpeningSpace e => f x)
    (map_smul Matrix.toEuclideanLin z A)

private theorem liftPhase {d : ℕ} (r : ℕ) (Q : Operator d) :
    extend r (1 + (Complex.I - 1) • Q) = 1 + (Complex.I - 1) • extend r Q := by
  rw [extend_def, map_add, map_smul, ← extend_def, ← extend_def, extend_one]

private theorem clm_phase {d : ℕ} (Q : Operator d) :
    clm (1 + (Complex.I - 1) • Q) = QuantumRewinding.phase (clm Q) := by
  simp only [clm_add, clm_smul, clm_one, QuantumRewinding.phase]

private theorem clm_projective {d : ℕ} (Q : Operator d) (hs : Qᴴ = Q) (hi : Q * Q = Q) :
    IsStarProjection (clm Q) where
  isIdempotentElem := by
    change (clm Q).comp (clm Q) = clm Q
    rw [← clm_mul, hi]
  isSelfAdjoint := by
    change (clm Q).adjoint = clm Q
    rw [← clm_adjoint, hs]

/-- Initializing the ancilla in its designated basis state. -/
private def zeroEmbedding (d : ℕ) {w : ℕ} (zero : Fin w) : Rect d (d*w) :=
  fun i j => if i = finProdFinEquiv (j, zero) then 1 else 0

private theorem initialize_adjoint_mul (d : ℕ) {w : ℕ} (zero : Fin w) :
    (zeroEmbedding d zero)ᴴ * zeroEmbedding d zero = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [zeroEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  · simp [zeroEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite,
      Matrix.one_apply_ne he, Ne.symm he]

private def projector {d : ℕ} (selected : Fin d → Bool) : Operator d :=
  diagonal (fun i => if selected i then 1 else 0)

private theorem projector_mul_self {d : ℕ} (selected : Fin d → Bool) :
    projector selected * projector selected = projector selected := by
  rw [projector, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  cases selected i <;> simp

private theorem projector_selfadjoint {d : ℕ} (selected : Fin d → Bool) :
    (projector selected)ᴴ = projector selected := by
  rw [projector, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  cases hs : selected i <;> simp [hs]

private def reset {d : ℕ} (w : ℕ) (value : Fin d) : Channel w d where
  rank := w
  kraus j := Matrix.single value j 1
  complete := by
    simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      mul_one, Matrix.sum_single_one]

private def selector {w : ℕ} {Label : Type*} [DecidableEq Label]
    (labelOf : Fin w → Label) (label : Label) : Operator w :=
  projector fun i => decide (labelOf i = label)

private theorem selector_sum {w : ℕ} {Label : Type*} [Fintype Label] [DecidableEq Label]
    (labelOf : Fin w → Label) : ∑ label, selector labelOf label = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [selector, projector, Matrix.sum_apply, eq_comm]
  · simp [selector, projector, Matrix.sum_apply, Matrix.diagonal_apply_ne _ he,
      Matrix.one_apply_ne he]

private def packedLabels {w d : ℕ} {Label : Type*} [Fintype Label]
    (channels : Label → Channel w d) :
    (Σ label, Fin (channels label).rank) ≃ Fin (Fintype.card (Σ label, Fin (channels label).rank)) :=
  Fintype.equivFin _

private def routedKraus {w d : ℕ} {Label : Type*} [DecidableEq Label]
    (labelOf : Fin w → Label) (channels : Label → Channel w d) (j : Σ label, Fin (channels label).rank) :
    Rect w d :=
  (channels j.1).kraus j.2 * selector labelOf j.1

private def route {w d : ℕ} {Label : Type*} [Fintype Label] [DecidableEq Label]
    (labelOf : Fin w → Label) (channels : Label → Channel w d) : Channel w d where
  rank := Fintype.card (Σ label, Fin (channels label).rank)
  kraus k := routedKraus labelOf channels ((packedLabels channels).symm k)
  complete := by
    rw [← (packedLabels channels).sum_comp, Fintype.sum_sigma]
    simp only [Equiv.symm_apply_apply]
    simp only [routedKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have branch (label : Label) :
        (∑ j, (selector labelOf label)ᴴ *
          (((channels label).kraus j)ᴴ * ((channels label).kraus j * selector labelOf label))) =
          selector labelOf label := by
      rw [← Matrix.mul_sum]
      simp_rw [← Matrix.mul_assoc ((channels label).kraus _)ᴴ, ← Matrix.sum_mul]
      rw [(channels label).complete, Matrix.one_mul, selector, projector_selfadjoint,
        projector_mul_self]
    calc
      _ = ∑ label, selector labelOf label := by
        apply Finset.sum_congr rfl
        intro label _
        exact branch label
      _ = 1 := selector_sum labelOf

/-- Read the stored flags and send the response on a match, keep the actual
abort view on abort, and reset to the fixed failure state on a remaining mismatch. -/
def finalize {w d : ℕ} (matchFlag abortFlag : Fin w → Bool)
    (answer abortView : Channel w d) (fallback : Fin d) : Channel w d :=
  route (Label := Fin 3)
    (fun i => if abortFlag i then 1 else if matchFlag i then 0 else 2)
    (fun label => if label = 0 then answer else if label = 1 then abortView else reset w fallback)

/-- The private inputs to the rewind program. The dilation includes the guessed
challenge, the verifier's circuit, and copies of the classical messages. -/
structure Circuit (d : ℕ) where
  workspace : ℕ
  zero : Fin workspace
  dilation : Matrix.unitaryGroup (Fin (d * workspace)) ℂ
  matchFlag : Fin (d * workspace) → Bool
  finish : Channel (d * workspace) d

namespace Circuit

/-- Assemble a private rewind program with its answer, abort, and failure behavior. -/
def ofDilation {d w : ℕ} (zero : Fin w) (U : Matrix.unitaryGroup (Fin (d*w)) ℂ)
    (matchFlag abortFlag : Fin (d*w) → Bool)
    (answer abortView : Channel (d*w) d) (fallback : Fin d) : Circuit d where
  workspace := w
  zero := zero
  dilation := U
  matchFlag := matchFlag
  finish := finalize matchFlag abortFlag answer abortView fallback

variable {d : ℕ} (C : Circuit d)

def U : Operator (d*C.workspace) := C.dilation.val
def Z : Rect d (d*C.workspace) := zeroEmbedding d C.zero
def M : Operator (d*C.workspace) := projector C.matchFlag

/-- The initialized forward execution through the challenge. -/
def forward : Rect d (d*C.workspace) := C.U * C.Z

/-- The five gates after initialization, in execution order from right to left. -/
def rewind : Rect d (d*C.workspace) :=
  C.U * (1 + (Complex.I - 1) • (C.Z * C.Zᴴ)) * C.Uᴴ *
    (1 + (Complex.I - 1) • C.M) * C.forward

private theorem U_adjoint_mul : C.Uᴴ * C.U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp C.dilation.property

private theorem U_mul_adjoint : C.U * C.Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp C.dilation.property

private theorem forward_adjoint_mul : C.forwardᴴ * C.forward = 1 := by
  rw [forward, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C.Uᴴ,
    C.U_adjoint_mul, Matrix.one_mul, Z, initialize_adjoint_mul]

private theorem range_matrix :
    C.U * (1 + (Complex.I - 1) • (C.Z * C.Zᴴ)) * C.Uᴴ =
      1 + (Complex.I - 1) • (C.forward * C.forwardᴴ) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, C.U_mul_adjoint, Matrix.mul_smul,
    Matrix.smul_mul, forward, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem rewind_matrix :
    C.rewind = (1 + (Complex.I - 1) • (C.forward * C.forwardᴴ)) *
      (1 + (Complex.I - 1) • C.M) * C.forward := by
  rw [rewind, C.range_matrix]

/-- Lift the initialized dilation first past the verifier's reference, then past
the extra register used to purify the current hybrid state. -/
def J (r p : ℕ) : OpeningSpace ((d*r)*p) →ₗᵢ[ℂ] OpeningSpace (((d*C.workspace)*r)*p) where
  toLinearMap := (clm (extend p (extend r C.forward))).toLinearMap
  norm_map' := by
    apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2
    rw [← clm_adjoint, ← clm_mul, ← extend_adjoint, ← extend_mul, ← extend_adjoint,
      ← extend_mul, C.forward_adjoint_mul, extend_one, extend_one, clm_one]

/-- The matching projector on the private basis, acting trivially on both
external registers. -/
def P (r p : ℕ) : OpeningSpace (((d*C.workspace)*r)*p) →L[ℂ]
    OpeningSpace (((d*C.workspace)*r)*p) :=
  clm (extend p (extend r C.M))

theorem P_projective (r p : ℕ) : IsStarProjection (C.P r p) where
  isIdempotentElem := by
    change (C.P r p).comp (C.P r p) = C.P r p
    rw [P, ← clm_mul, ← extend_mul, ← extend_mul, M, projector_mul_self]
  isSelfAdjoint := by
    change (C.P r p).adjoint = C.P r p
    rw [P, ← clm_adjoint, ← extend_adjoint, ← extend_adjoint, M, projector_selfadjoint]

private theorem j_clm (r p : ℕ) :
    (C.J r p).toContinuousLinearMap = clm (extend p (extend r C.forward)) :=
  rfl

/-- The gate sequence implements the two-phase map used by the rewind bound. -/
theorem rewind_eq (r p : ℕ) :
    clm (extend p (extend r C.rewind)) = QuantumRewinding.oneRewind (C.J r p) (C.P r p) := by
  rw [C.rewind_matrix]
  simp only [extend_mul, liftPhase, clm_mul, clm_phase]
  unfold QuantumRewinding.oneRewind QuantumRewinding.rangeProjection
  rw [C.j_clm, P, ← clm_adjoint, ← extend_adjoint, ← extend_adjoint]
  simp only [ContinuousLinearMap.comp_assoc]

private theorem rewind_adjoint_mul : C.rewindᴴ * C.rewind = 1 := by
  apply clm_injective
  rw [clm_mul, clm_adjoint, clm_one]
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
  intro x
  have hR : IsStarProjection (clm (C.forward * C.forwardᴴ)) := by
    apply clm_projective
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.forwardᴴ, C.forward_adjoint_mul, Matrix.one_mul]
  have hM : IsStarProjection (clm C.M) :=
    clm_projective _ (projector_selfadjoint _) (projector_mul_self _)
  have hJ := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (clm C.forward)).mpr
    (by rw [← clm_adjoint, ← clm_mul, C.forward_adjoint_mul, clm_one]) x
  rw [C.rewind_matrix, clm_mul, clm_mul, clm_phase, clm_phase, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, QuantumRewinding.phase_norm _ hR,
    QuantumRewinding.phase_norm _ hM, hJ]

/-- Execute the private rewind and return the final verifier output. -/
def instrument : Instrument Unit d where
  rank _ := C.finish.rank
  kraus _ j := C.finish.kraus j * C.rewind
  complete := by
    simp only [Fintype.sum_unique, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc (C.finish.kraus _)ᴴ, ← Matrix.sum_mul]
    rw [C.finish.complete, Matrix.one_mul, C.rewind_adjoint_mul]

/-- Interpret the same private simulator on a possibly entangled reference. -/
def referenceChannel (r : ℕ) : Channel (d*r) (d*r) :=
  liftChannel r {
    rank := C.instrument.rank ()
    kraus := C.instrument.kraus ()
    complete := by simpa using C.instrument.complete }

private def finalReference (r : ℕ) : Channel ((d*C.workspace)*r) (d*r) :=
  liftChannel r C.finish

private def projectedForward : Rect d (d*C.workspace) := C.M * C.forward

private def matchedInput {r : ℕ} (ρ : Operator (d*r)) : Operator ((d*C.workspace)*r) :=
  extend r C.projectedForward * ρ * (extend r C.projectedForward)ᴴ

/-- The match probability before either phase, including the original guess weight. -/
def matchProbability {r : ℕ} (ρ : Operator (d*r)) : ℝ := (C.matchedInput ρ).trace.re

/-- The subnormalized matched state after the answer and abort processing. -/
def matchedOutput {r : ℕ} (ρ : Operator (d*r)) : Operator (d*r) :=
  (C.finalReference r).apply (C.matchedInput ρ)

theorem matchedOutput_trace_re {r : ℕ} (ρ : Operator (d*r)) :
    (C.matchedOutput ρ).trace.re = C.matchProbability ρ := by
  rw [matchedOutput, Channel.trace_apply, matchProbability]

theorem matchedOutput_pos {r : ℕ} {ρ : Operator (d*r)} (hρ : ρ.PosSemidef) :
    (C.matchedOutput ρ).PosSemidef :=
  (C.finalReference r).apply_pos (hρ.mul_mul_conjTranspose_same _)

private theorem projectedForward_eq (r p : ℕ) :
    clm (extend p (extend r C.projectedForward)) = (C.P r p).comp (C.J r p).toContinuousLinearMap := by
  rw [projectedForward, extend_mul, extend_mul, clm_mul, P, C.j_clm]

private theorem referenceChannel_apply (r : ℕ) (ρ : Operator (d*r)) :
    (C.referenceChannel r).apply ρ =
      (C.finalReference r).apply (extend r C.rewind * ρ * (extend r C.rewind)ᴴ) := by
  simp only [referenceChannel, finalReference, liftChannel, Channel.apply, instrument,
    extend_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rfl

/-- The final verifier test pulled back through the response channel and
extended by the identity on the purification register. -/
def effect {r : ℕ} (p : ℕ) (T : Operator (d*r)) :
    OpeningSpace (((d*C.workspace)*r)*p) →L[ℂ] OpeningSpace (((d*C.workspace)*r)*p) :=
  clm (extend p ((C.finalReference r).pullback T))

theorem effect_contract {r : ℕ} (p : ℕ) (T : Operator (d*r))
    (hT : T.PosSemidef) (hc : (1 - T).PosSemidef) : ‖C.effect p T‖ ≤ 1 := by
  let F := (C.finalReference r).pullback T
  change ‖extend p F‖ ≤ 1
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (extend_pos ((C.finalReference r).pullback_pos hT)).nonneg).mpr ?_
  apply sub_nonneg.mp
  have he : extend p (1 - F) = 1 - extend p F := by
    rw [extend_def, map_sub, ← extend_def, ← extend_def, extend_one]
  rw [← he]
  exact (extend_pos ((C.finalReference r).pullback_complement_pos hc)).nonneg

end Circuit

private def vecIndex (d p : ℕ) : Fin (d*p) ≃ Fin p × Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

private def vectorize {d p : ℕ} (B : Rect p d) : OpeningSpace (d*p) :=
  WithLp.toLp 2 (B.vec ∘ vecIndex d p)

private theorem extend_vecIndex {d e : ℕ} (p : ℕ) (A : Rect d e) :
    extend p A = ((1 : Operator p) ⊗ₖ A).submatrix (vecIndex e p) (vecIndex d p) := by
  ext i j
  exact mul_comm _ _

private theorem clm_extend_vectorize {d e p : ℕ} (A : Rect d e) (B : Rect p d) :
    clm (extend p A) (vectorize B) = vectorize (A * B) := by
  change WithLp.toLp 2 (extend p A *ᵥ (B.vec ∘ vecIndex d p)) =
    WithLp.toLp 2 ((A * B).vec ∘ vecIndex e p)
  rw [extend_vecIndex, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, ← Matrix.vec_mul_eq_mulVec]

private theorem inner_vectorize {d p : ℕ} (A B : Rect p d) :
    ⟪vectorize A, vectorize B⟫_ℂ = (Aᴴ * B).trace := by
  rw [← Matrix.star_vec_dotProduct_vec]
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  change (∑ i, star (A.vec (vecIndex d p i)) * B.vec (vecIndex d p i)) =
    ∑ i, star (A.vec i) * B.vec i
  exact (vecIndex d p).sum_comp (fun i : Fin p × Fin d => star (A.vec i) * B.vec i)

private def unvectorize {d p : ℕ} (x : OpeningSpace (d*p)) : Rect p d :=
  fun i j => WithLp.ofLp x ((vecIndex d p).symm (j, i))

private theorem vectorize_unvectorize {d p : ℕ} (x : OpeningSpace (d*p)) :
    vectorize (unvectorize x) = x := by
  apply (WithLp.equiv ..).injective
  funext i
  change WithLp.ofLp x ((vecIndex d p).symm (vecIndex d p i)) = WithLp.ofLp x i
  rw [Equiv.symm_apply_apply]

/-- The reduced density of a pure input after discarding its last register. -/
def densityOf {d p : ℕ} (x : OpeningSpace (d*p)) : Operator d :=
  unvectorize x * (unvectorize x)ᴴ

theorem densityOf_pos {d p : ℕ} (x : OpeningSpace (d*p)) : (densityOf x).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem densityOf_trace {d p : ℕ} (x : OpeningSpace (d*p)) : (densityOf x).trace = (‖x‖ : ℂ)^2 := by
  rw [densityOf, Matrix.trace_mul_comm, ← inner_vectorize, vectorize_unvectorize,
    inner_self_eq_norm_sq_to_K]
  rfl

private theorem trace_vectorized {d e p : ℕ} (A : Rect d e) (B : Rect p d) (T : Operator e) :
    ⟪clm (extend p A) (vectorize B), clm (extend p T) (clm (extend p A) (vectorize B))⟫_ℂ =
      (T * (A * (B * Bᴴ) * Aᴴ)).trace := by
  rw [clm_extend_vectorize, clm_extend_vectorize, inner_vectorize, Matrix.trace_mul_comm,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A chosen matrix square root gives a purification of every positive prefix. -/
def purify {s : ℕ} (ρ : Operator s) (_ : ρ.PosSemidef) : OpeningSpace (s*s) :=
  vectorize (CFC.sqrt ρ)

theorem sqrt_factor {s : ℕ} (ρ : Operator s) (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
  have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (CFC.sqrt_nonneg ρ).posSemidef.1
  rw [hs, ← sq, CFC.sq_sqrt ρ hρ.nonneg]

theorem purify_norm {s : ℕ} (ρ : Operator s) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) : ‖purify ρ hρ‖ = 1 := by
  have h : ⟪purify ρ hρ, purify ρ hρ⟫_ℂ = 1 := by
    rw [purify, inner_vectorize, Matrix.trace_mul_comm, sqrt_factor ρ hρ, htrace]
  have hs : RCLike.re ⟪purify ρ hρ, purify ρ hρ⟫_ℂ = 1 := congrArg Complex.re h
  rw [inner_self_eq_norm_sq] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hs)

/-- A gate on the original register has the same trace mass as its action
on a purification of that register. -/
theorem norm_purified_action {d e : ℕ} (A : Rect d e) (ρ : Operator d) (hρ : ρ.PosSemidef) :
    ‖clm (extend d A) (purify ρ hρ)‖ ^ 2 = (A * ρ * Aᴴ).trace.re := by
  have h := trace_vectorized A (CFC.sqrt ρ) (1 : Operator e)
  rw [extend_one, clm_one, one_apply_eq_self, Matrix.one_mul,
    sqrt_factor ρ hρ] at h
  have hr : RCLike.re ⟪clm (extend d A) (purify ρ hρ),
      clm (extend d A) (purify ρ hρ)⟫_ℂ = (A * ρ * Aᴴ).trace.re := congrArg Complex.re h
  rw [inner_self_eq_norm_sq] at hr
  exact hr

theorem Circuit.matchProbability_pure {d : ℕ} (C : Circuit d) (r p : ℕ)
    (x : OpeningSpace ((d*r)*p)) :
    C.matchProbability (densityOf (d := d*r) (p := p) x) = ‖C.P r p (C.J r p x)‖ ^ 2 := by
  have h := trace_vectorized (extend r C.projectedForward) (unvectorize x)
    (1 : Operator ((d*C.workspace)*r))
  rw [extend_one, clm_one, one_apply_eq_self, Matrix.one_mul,
    vectorize_unvectorize, C.projectedForward_eq] at h
  have hr : RCLike.re ⟪C.P r p (C.J r p x), C.P r p (C.J r p x)⟫_ℂ =
      C.matchProbability (densityOf (d := d*r) (p := p) x) := congrArg Complex.re h
  rw [inner_self_eq_norm_sq] at hr
  exact hr.symm

theorem Circuit.matchedBorn {d r : ℕ} (C : Circuit d) (ρ T : Operator (d*r))
    (hρ : ρ.PosSemidef) :
    (T * C.matchedOutput ρ).trace.re =
      (⟪C.P r (d*r) (C.J r (d*r) (purify ρ hρ)),
        C.effect (d*r) T (C.P r (d*r) (C.J r (d*r) (purify ρ hρ)))⟫_ℂ).re := by
  have h := trace_vectorized (extend r C.projectedForward) (CFC.sqrt ρ)
    ((C.finalReference r).pullback T)
  rw [sqrt_factor ρ hρ, C.projectedForward_eq] at h
  rw [Circuit.matchedOutput, Channel.trace_dual]
  exact (congrArg Complex.re h).symm

/-- The actual private rewind channel has the tested Born probability of the
two-phase output on a purification of the reachable prefix. This identity
holds for every positive input and every test, including entangled inputs. -/
theorem Circuit.purifiedBorn {d r : ℕ} (C : Circuit d) (ρ T : Operator (d*r))
    (hρ : ρ.PosSemidef) :
    (T * (C.referenceChannel r).apply ρ).trace.re =
      (⟪QuantumRewinding.oneRewind (C.J r (d*r)) (C.P r (d*r)) (purify ρ hρ),
        C.effect (d*r) T
          (QuantumRewinding.oneRewind (C.J r (d*r)) (C.P r (d*r)) (purify ρ hρ))⟫_ℂ).re := by
  rw [← C.rewind_eq, Circuit.effect, purify, trace_vectorized, sqrt_factor ρ hρ,
    C.referenceChannel_apply, Channel.trace_dual]

end
end OwfCommit.RewindCircuit
