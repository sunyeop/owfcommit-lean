import OwfCommit.Opening.OpeningReadout

/-! The first-branch bound with an actual acceptance projection and a
blank-initialized finite work register. -/
namespace OwfCommit.PhysicalReadout

open Matrix RewindCircuit CompilerTarget TwoPhaseCommitment OpeningReadout
open scoped Classical Kronecker ComplexOrder InnerProductSpace ENNReal Matrix.Norms.L2Operator
noncomputable section

/-- The supplied finite measurement dilation. The compression equation is
stated at the use site, where its test effect and orientation are known. -/
structure Dilation (d : ℕ) where
  workspace : ℕ
  blank : Fin workspace
  accept : Operator (d * workspace)
  hermitian : acceptᴴ = accept
  projective : accept * accept = accept

def Dilation.init {d : ℕ} (G : Dilation d) : Rect d (d*G.workspace) :=
  InstrumentDilation.zeroEmbedding d G.blank

def system {d p : ℕ} (j : Fin (d*p)) : Fin d := (finProdFinEquiv.symm j).1

private abbrev select {d : ℕ} (p : Fin d → Bool) := EdgeDephasing.selectionProjector p

theorem select_clm {d : ℕ} (p : Fin d → Bool) (v : OpeningSpace d) (j : Fin d) :
    clm (select p) v j = if p j then v j else 0 := by
  change (Matrix.diagonal (fun k => if p k then (1 : ℂ) else 0) *ᵥ WithLp.ofLp v) j = _
  rw [Matrix.mulVec_diagonal]
  cases p j <;> simp

theorem lifted_select {d p : ℕ} (pick : Fin d → Bool) :
    extend p (select pick) = select (pick ∘ (system : Fin (d*p) → Fin d)) := by
  unfold select
  rw [extend, Matrix.reindex_apply, EdgeDephasing.selectionProjector,
    ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  ext a b : 1
  by_cases eq : a = b
  · subst b
    simp [EdgeDephasing.selectionProjector, system]
  · have diff : finProdFinEquiv.symm a ≠ (finProdFinEquiv.symm b : Fin d × Fin p) :=
      fun same => eq (finProdFinEquiv.symm.injective same)
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ diff, EdgeDephasing.selectionProjector,
      Matrix.diagonal_apply_ne _ eq]

theorem coord_projection {d : ℕ} (p : Fin d → Bool) (v : OpeningSpace d) :
    (ControlledOpening.Circuit.coordinateSupport p).starProjection v = clm (select p) v := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro i hi
    rw [select_clm]
    simp [hi]
  · intro w hw
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    change w i * star (v i - (clm (select p) v) i) = 0
    cases hi : p i
    · rw [show w i = 0 from hw i hi, zero_mul]
    · simp [select_clm,hi]

namespace Dilation
variable {d : ℕ} (G : Dilation d)

theorem init_iso : G.initᴴ * G.init = 1 := by
  ext i j
  by_cases eq : i = j
  · subst j
    simp [init, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  · simp [init, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mul_ite, Matrix.one_apply_ne eq, Ne.symm eq]

theorem init_select (p : Fin d → Bool) : select (p ∘ system) * G.init = G.init * select p := by
  unfold select EdgeDephasing.selectionProjector
  ext j i
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases eq : j = finProdFinEquiv (i,G.blank)
  · subst j
    simp [init,InstrumentDilation.zeroEmbedding,system]
  · simp [init,InstrumentDilation.zeroEmbedding,eq]

def acceptSpace (p : ℕ) : Submodule ℂ (OpeningSpace ((d*G.workspace)*p)) :=
  (clm (extend p G.accept)).range

theorem accept_projector (p : ℕ) :
    (G.acceptSpace p).starProjection = clm (extend p G.accept) := by
  have hp : IsStarProjection (clm (extend p G.accept)) := by
    constructor
    ·
      change (clm (extend p G.accept)).comp (clm (extend p G.accept)) = clm (extend p G.accept)
      rw [← clm_mul, ← extend_mul, G.projective]
    ·
      change (clm (extend p G.accept)).adjoint = clm (extend p G.accept)
      rw [← clm_adjoint, ← extend_adjoint, G.hermitian]
  exact ((isStarProjection_iff_eq_starProjection_range.mp hp).2).symm

def prepare (ρ : Operator d) : Operator (d*G.workspace) := G.init * ρ * G.initᴴ

theorem prepare_pos {ρ : Operator d} (positive : ρ.PosSemidef) : (G.prepare ρ).PosSemidef :=
  positive.mul_mul_conjTranspose_same _

theorem prepare_trace (ρ : Operator d) : (G.prepare ρ).trace = ρ.trace := by
  rw [prepare,Matrix.trace_mul_cycle,G.init_iso,one_mul]

theorem select_prepare (pick : Fin d → Bool) (ρ : Operator d) :
    select (pick ∘ system) * G.prepare ρ * (select (pick ∘ system))ᴴ =
      G.prepare (EdgeDephasing.selection pick ρ) := by
  unfold prepare
  rw [EdgeDephasing.selection_eq_conjugation]
  let big := select (pick ∘ (system : Fin (d*G.workspace) → Fin d))
  let small := select pick
  have push : big * G.init = G.init * small := G.init_select pick
  have pull : G.initᴴ * bigᴴ = smallᴴ * G.initᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose push
  change big * (G.init * ρ * G.initᴴ) * bigᴴ = G.init * (small * ρ * smallᴴ) * G.initᴴ
  calc
    _ = (big * G.init) * ρ * (G.initᴴ * bigᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [push,pull]; simp only [Matrix.mul_assoc]

theorem accept_trace (ρ : Operator d) :
    (G.accept * G.prepare ρ * G.acceptᴴ).trace = (G.initᴴ * G.accept * G.init * ρ).trace := by
  rw [Matrix.trace_mul_cycle,G.hermitian,G.projective]
  unfold prepare
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end Dilation

def reflect {d : ℕ} (G : Dilation d) : Operator (d*G.workspace) :=
  1 - (2 : ℂ) • G.accept

theorem reflect_apply {d : ℕ} (G : Dilation d) (p : ℕ)
    (v : OpeningSpace ((d*G.workspace)*p)) :
    -(G.acceptSpace p).reflection v = clm (extend p (reflect G)) v := by
  have scalar : extend p ((2 : ℂ) • G.accept) = (2 : ℂ) • extend p G.accept := by
    ext i j
    simp only [extend, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_mul_assoc]
  rw [Submodule.reflection_apply,G.accept_projector,reflect,OpeningEffectDilation.extend_one_sub,scalar]
  apply (WithLp.equiv 2 (Fin ((d*G.workspace)*p) → ℂ)).injective
  funext j
  simp only [two_smul,WithLp.equiv_apply,PiLp.neg_apply,PiLp.sub_apply,PiLp.add_apply]
  change -((clm (extend p G.accept) v) j + (clm (extend p G.accept) v) j - v j) =
    ((1 - (extend p G.accept + extend p G.accept)) *ᵥ WithLp.ofLp v) j
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.add_mulVec,Pi.sub_apply,Pi.add_apply]
  change -(((extend p G.accept) *ᵥ WithLp.ofLp v) j +
    ((extend p G.accept) *ᵥ WithLp.ofLp v) j - v j) =
    v j - (((extend p G.accept) *ᵥ WithLp.ofLp v) j +
      ((extend p G.accept) *ᵥ WithLp.ofLp v) j)
  ring

section Row
variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
    {test : OpeningTest} (D : Row A R n i test) (G : Dilation test.dim)

private abbrev dim := test.dim * G.workspace
private abbrev ρ := G.prepare (D.selected false)
private abbrev ψ := purify (ρ D G) (G.prepare_pos (D.selected_pos false))
private abbrev accept := G.acceptSpace (dim G)
private def original (j : Fin (dim G * dim G)) : Fin test.dim := system (system j)

private def gate (p : Fin test.dim → Bool) : Operator (dim G) :=
  select (p ∘ system)

private def part (p : Fin test.dim → Bool) : OpeningSpace (dim G * dim G) :=
  clm (extend (dim G) (gate G p)) (ψ D G)

private theorem part_entry (p : Fin test.dim → Bool) (j : Fin (dim G * dim G)) :
    part D G p j = if p (original G j) then ψ D G j else 0 := by
  unfold part
  rw [show gate G p = select (p ∘ (system : Fin (dim G) → Fin test.dim)) from rfl,
    lifted_select, select_clm]
  rfl

private theorem prepared_bound : ‖ψ D G‖^2 ≤ 1 := by
  have h := norm_purified_action (1 : Operator (dim G)) (ρ D G) (G.prepare_pos (D.selected_pos false))
  simp only [extend_one,clm_one,one_apply_eq_self,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] at h
  change ‖ψ D G‖^2 = _ at h
  rw [h,G.prepare_trace,D.selected_trace]
  exact OpeningHybrid.verified_trace _ _ _

private def basisBit (j : Fin (dim G * dim G)) := test.bit (original G j)
private def basisWitness (j : Fin (dim G * dim G)) := test.witness (original G j)
private def basisLabel (j : Fin (dim G * dim G)) := D.label (original G j)

private def history : ReflectedHistory :=
  CompilerReadout.history (basisLabel D G) (accept G) (ψ D G)

private theorem state_eq (b : Bool) : (history D G).state b = part D G (D.pick b) := by
  apply (WithLp.equiv 2 (Fin (dim G * dim G) → ℂ)).injective
  funext j
  change (if (D.label (original G j)).any (fun z => z.1 == b) then ψ D G j else 0) = part D G (D.pick b) j
  rw [part_entry,D.pick_eq]

private theorem valid_eq (b : Bool) :
    (history D G).valid b = ControlledOpening.Circuit.coordinateSupport (D.pick b ∘ original G) := by
  change ControlledOpening.Circuit.coordinateSupport _ = _
  congr 1
  funext j
  exact D.pick_eq b (original G j)

private theorem part_add :
    part D G (D.pick false) + part D G (D.pick true) = part D G D.accepted := by
  apply (WithLp.equiv 2 (Fin (dim G * dim G) → ℂ)).injective
  funext j
  change part D G (D.pick false) j + part D G (D.pick true) j = part D G D.accepted j
  simp only [part_entry]
  have split (ok b : Bool) (z : ℂ) :
      (if ok && (b == false) then z else 0) + (if ok && (b == true) then z else 0) =
        if ok then z else 0 := by cases ok <;> cases b <;> simp
  exact split _ _ _

private theorem coherent_kept : EdgeDephasing.selection D.accepted (D.selected false) = D.selected false := by
  have zero {d : ℕ} (bs : List (Fin d → Bool)) (k : ℕ) (ρ : Operator d)
      (j l : Fin d) (h : ρ j l = 0) : OpeningHybrid.phaseBefore bs k ρ j l = 0 := by
    induction bs generalizing k ρ with
    | nil => exact h
    | cons bit bs ih =>
      cases k with
      | zero => exact h
      | succ k => apply ih; simp [XorHybrid.phaseFlip,h]
  ext j l : 1
  cases legal : (D.accepted j && D.accepted l)
  · have h : D.selected false j l = 0 := by
      apply zero
      change (if (R.protocol A.copies.protocol).verify n (test.transcript j) (test.bit j) (test.witness j) &&
        (R.protocol A.copies.protocol).verify n (test.transcript l) (test.bit l) (test.witness l) &&
        (!false || (test.bit j == test.bit l)) then test.state j l else 0) = 0
      rw [D.transcript_eq j,D.transcript_eq l]
      change (if (D.accepted j && D.accepted l) && (!false || (test.bit j == test.bit l))
        then test.state j l else 0) = 0
      simp [legal]
    simp [EdgeDephasing.selection,legal,h]
  · simp [EdgeDephasing.selection,legal]

private theorem acceptance_part (negate : Bool)
    (compression : G.initᴴ * G.accept * G.init = OpeningHybrid.effect test negate) (p : Fin test.dim → Bool) :
    ‖(accept G).starProjection (part D G p)‖^2 =
      OpeningHybrid.born (OpeningHybrid.effect test negate) (EdgeDephasing.selection p (D.selected false)) := by
  rw [G.accept_projector]
  change ‖clm (extend (dim G) G.accept)
    (clm (extend (dim G) (gate G p)) (purify (ρ D G) (G.prepare_pos (D.selected_pos false))))‖^2 = _
  rw [← ContinuousLinearMap.comp_apply, ← clm_mul, ← extend_mul, norm_purified_action]
  have arrange : (G.accept * gate G p) * ρ D G * (G.accept * gate G p)ᴴ =
      G.accept * (gate G p * ρ D G * (gate G p)ᴴ) * G.acceptᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [arrange]
  change (G.accept * (select (p ∘ system) * ρ D G * (select (p ∘ system))ᴴ) * G.acceptᴴ).trace.re = _
  rw [G.select_prepare,G.accept_trace,compression]
  rfl

private theorem acceptance (negate measure : Bool)
    (compression : G.initᴴ * G.accept * G.init = OpeningHybrid.effect test negate) :
    ReflectedScore.acceptance (history D G) measure =
      OpeningHybrid.born (OpeningHybrid.effect test negate) (D.selected measure) := by
  let s (b : Bool) : OpeningSpace (dim G * dim G) := (history D G).state b
  cases measure
  · change ‖(accept G).starProjection (s false + s true)‖^2 = _
    rw [show s false = _ from state_eq D G false, show s true = _ from state_eq D G true, part_add D G,
      acceptance_part D G negate compression,coherent_kept D]
  · change ‖(accept G).starProjection (s false)‖^2 + ‖(accept G).starProjection (s true)‖^2 = _
    rw [show s false = _ from state_eq D G false, show s true = _ from state_eq D G true,
      acceptance_part D G negate compression,acceptance_part D G negate compression,D.selected_measured,
      Fintype.sum_bool]
    simp only [OpeningHybrid.born,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
    exact add_comm _ _

private theorem alpha :
    (history D G).alpha = (test.challengeState (R.protocol A.copies.protocol) n false).trace.re := by
  have mass (b : Bool) : ‖(history D G).state b‖^2 =
      (EdgeDephasing.selection (D.pick b) (D.selected false)).trace.re := by
    have eq := congrArg (fun v : OpeningSpace (dim G * dim G) => ‖v‖^2) (state_eq D G b)
    refine eq.trans ?_
    change ‖clm (extend (dim G) (gate G (D.pick b)))
      (purify (ρ D G) (G.prepare_pos (D.selected_pos false)))‖^2 = _
    rw [norm_purified_action]
    change (select (D.pick b ∘ system) * ρ D G * (select (D.pick b ∘ system))ᴴ).trace.re = _
    rw [G.select_prepare,G.prepare_trace]
  rw [ReflectedHistory.alpha,mass false,mass true,← Complex.add_re,← trace_add]
  have dephase := D.selected_measured
  rw [Fintype.sum_bool] at dephase
  rw [add_comm,← dephase,D.selected_trace]

private def attempt (targetBit b : Bool) : Operator (dim G) :=
  if b = targetBit then gate G (D.pick (!b)) * reflect G * gate G (D.pick b)
  else gate G (D.pick b)

private theorem opposite_gate (b : Bool) :
    (history D G).opposite b =
      clm (extend (dim G) (gate G (D.pick (!b)) * reflect G * gate G (D.pick b))) (ψ D G) := by
  have same (U V : Submodule ℂ (OpeningSpace (dim G * dim G))) (equal : U = V)
      (v : OpeningSpace (dim G * dim G)) : U.starProjection v = V.starProjection v := by
    subst V
    rfl
  unfold ReflectedHistory.opposite
  refine (same _ _ (valid_eq D G (!b)) _).trans ?_
  change (ControlledOpening.Circuit.coordinateSupport (D.pick (!b) ∘ original G)).starProjection
    (-(G.acceptSpace (dim G)).reflection ((history D G).state b)) = _
  rw [show (history D G).state b = _ from state_eq D G b,coord_projection,reflect_apply,part]
  have choice : select (D.pick (!b) ∘ original G) = extend (dim G) (gate G (D.pick (!b))) :=
    (lifted_select (D.pick (!b) ∘ (system : Fin (dim G) → Fin test.dim))).symm
  rw [choice]
  simp only [extend_mul,clm_mul,ContinuousLinearMap.comp_apply]

end Row

section Native
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {K : ProtocolGrid.KeyWire F} {f : FunctionFamily d}
    {R : PublicStop.Rule} {n : ℕ} {i : Fin ((ProtocolGrid.schedule K f).copies.count n)}
    {test : OpeningTest} (D : Row (ProtocolGrid.schedule K f) R n i test) (G : Dilation test.dim)

private abbrev schedule := ProtocolGrid.schedule K f

private def targetBit (positive : 1 ≤ n) (a : Bits (F.width n)) : Bool :=
  xor D.mask (((schedule (K := K) (f := f)).primitives n).bitHash (List.ofFn D.seed)
    (List.ofFn ((Equiv.cast (congrArg Bits (ProtocolGrid.inputWidth K f n positive))).symm a)))

/-- The total Born mass of all coordinates retained by the physical gates. -/
def retainedMass (positive : 1 ≤ n) (a : Bits (F.width n)) : ℝ :=
  ∑ b : Bool, let B := attempt D G (targetBit D positive a) b
  (B * ρ D G * Bᴴ).trace.re

private def proofReadout (positive : 1 ≤ n) : Readout (F.targetHashGame.hash n D.decodedKey) :=
  CompilerReadout.nativeReadout K f positive R i D.transcript (basisBit G) (basisWitness G)
    (accept G) (ψ D G) (prepared_bound D G) D.head D.header D.seed D.mask D.packet

private theorem vector_gate (positive : 1 ≤ n) (a : Bits (F.width n)) (b : Bool) :
    (proofReadout D G positive).vector a b =
      clm (extend (dim G) (attempt D G (targetBit D positive a) b)) (ψ D G) := by
  unfold Readout.vector attempt
  change (if b = targetBit D positive a then (history D G).opposite b else (history D G).state b) = _
  by_cases selected : b = targetBit D positive a
  · rw [ite_eq_left selected,ite_eq_left selected,opposite_gate]
  · rw [ite_eq_right selected,ite_eq_right selected,state_eq]
    rfl

private theorem retained_eq_mass (positive : 1 ≤ n) (a : Bits (F.width n)) :
    (∑ b : Bool, ‖(proofReadout D G positive).vector a b‖^2) =
      retainedMass D G positive a := by
  unfold retainedMass
  apply Finset.sum_congr rfl
  intro b _
  have norm := congrArg (fun v : OpeningSpace (dim G * dim G) => ‖v‖^2) (vector_gate D G positive a b)
  refine norm.trans ?_
  exact norm_purified_action _ _ _

private theorem collision_witness (positive : 1 ≤ n) (a : Bits (F.width n))
    (matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash)
    (b : Bool) (j : Fin (proofReadout D G positive).history.dim)
    (nonzero : (proofReadout D G positive).vector a b j ≠ 0) :
    ∃ x, (proofReadout D G positive).string j = some x ∧ x ≠ a ∧
      F.targetHashGame.hash n D.decodedKey x = F.targetHashGame.hash n D.decodedKey a := by
  have first : (proofReadout D G positive).first = true := by
    change (!D.head.second) = true
    simp [D.first]
  exact (proofReadout D G positive).valid_output a first matching b j nonzero

private def coordinateMass (positive : 1 ≤ n) (a : Bits (F.width n)) (b : Bool)
    (j : Fin (dim G)) : ℝ :=
  let B := attempt D G (targetBit D positive a) b
  (B * ρ D G * Bᴴ) j j |>.re

private theorem coordinate_nonneg (positive : 1 ≤ n) (a : Bits (F.width n)) (b : Bool) (j : Fin (dim G)) :
    0 ≤ coordinateMass D G positive a b j := by
  let B := attempt D G (targetBit D positive a) b
  have h : (B * ρ D G * Bᴴ).PosSemidef :=
    (G.prepare_pos (D.selected_pos false)).mul_mul_conjTranspose_same B
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).1

private theorem coordinate_sum (positive : 1 ≤ n) (a : Bits (F.width n)) :
    (∑ b : Bool, ∑ j : Fin (dim G), coordinateMass D G positive a b j) =
      retainedMass D G positive a := by
  simp only [retainedMass,coordinateMass,Matrix.trace,Matrix.diag,Complex.re_sum]

private theorem coordinate_purified (positive : 1 ≤ n) (a : Bits (F.width n)) (b : Bool)
    (j : Fin (dim G)) :
    coordinateMass D G positive a b j =
      ∑ u : Fin (dim G), ‖(proofReadout D G positive).vector a b (finProdFinEquiv (j,u))‖^2 := by
  let B := attempt D G (targetBit D positive a) b
  let choose := fun k : Fin (dim G) => decide (k = j)
  let project := select choose
  let padded := clm (extend (dim G) (project * B)) (ψ D G)
  have traceSq : ‖padded‖^2 = coordinateMass D G positive a b j := by
    change ‖clm (extend (dim G) (project * B)) (purify (ρ D G) (G.prepare_pos (D.selected_pos false)))‖^2 = _
    rw [norm_purified_action]
    have eq : (project * B) * ρ D G * (project * B)ᴴ =
        project * (B * ρ D G * Bᴴ) * projectᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [eq]
    change (select choose * (B * ρ D G * Bᴴ) * (select choose)ᴴ).trace.re = _
    rw [← EdgeDephasing.selection_eq_conjugation]
    simp [choose,coordinateMass,B,Matrix.trace,Matrix.diag,EdgeDephasing.selection]
  rw [← traceSq, EuclideanSpace.norm_sq_eq,
    ← (finProdFinEquiv : Fin (dim G) × Fin (dim G) ≃ Fin (dim G * dim G)).sum_comp, Fintype.sum_prod_type]
  have entries (k u : Fin (dim G)) :
      padded (finProdFinEquiv (k,u)) =
        if k = j then (proofReadout D G positive).vector a b (finProdFinEquiv (k,u)) else 0 := by
    change clm (extend (dim G) (select choose * B)) (ψ D G) (finProdFinEquiv (k,u)) = _
    rw [extend_mul,clm_mul,ContinuousLinearMap.comp_apply,lifted_select,select_clm]
    simp only [Function.comp_apply,system,Equiv.symm_apply_apply,choose,decide_eq_true_eq]
    have vec := congrArg (fun v : OpeningSpace (dim G * dim G) => v (finProdFinEquiv (k,u)))
      (vector_gate D G positive a b)
    rw [← vec]
  simp_rw [entries]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ ne
    simp [ne]
  · simp

private def word (positive : 1 ≤ n) (j : Fin (dim G)) : Option (Bits (F.width n)) :=
  ((D.label (system j)).map Prod.snd).map (Equiv.cast (congrArg Bits (ProtocolGrid.inputWidth K f n positive)))

private theorem coordinate_valid (positive : 1 ≤ n) (a : Bits (F.width n))
    (matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash)
    (b : Bool) (j : Fin (dim G)) (nonzero : coordinateMass D G positive a b j ≠ 0) :
    accepts (F.targetHashGame.hash n D.decodedKey) a (word D G positive j) = true := by
  have existsNonzero : ∃ u : Fin (dim G), (proofReadout D G positive).vector a b (finProdFinEquiv (j,u)) ≠ 0 := by
    by_contra! allZero
    apply nonzero
    rw [coordinate_purified]
    simp [allZero]
  obtain ⟨u,nonzero⟩ := existsNonzero
  obtain ⟨x,wordEq,different,hash⟩ := collision_witness D G positive a matching b (finProdFinEquiv (j,u)) nonzero
  have same : (proofReadout D G positive).string (finProdFinEquiv (j,u)) = word D G positive j := by
    change word D G positive (system (finProdFinEquiv (j,u))) = word D G positive j
    simp only [system,Equiv.symm_apply_apply]
  rw [← same, wordEq]
  simp [accepts,different,hash]

private theorem retained_le_one (positive : 1 ≤ n) (a : Bits (F.width n)) :
    retainedMass D G positive a ≤ 1 := by
  rw [← retained_eq_mass D G positive a]
  exact ((proofReadout D G positive).vector_bounds a).2.trans (proofReadout D G positive).normalized

private def outcomes (positive : 1 ≤ n) (a : Bits (F.width n)) : PMF (Option (Bool × Fin (dim G))) :=
  PMF.ofFintype (fun
    | none => ENNReal.ofReal (1 - retainedMass D G positive a)
    | some (b,j) => ENNReal.ofReal (coordinateMass D G positive a b j)) (by
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      simp only
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => coordinate_nonneg D G positive a _ j)]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun b _ => Finset.sum_nonneg fun j _ => coordinate_nonneg D G positive a b j),
        coordinate_sum, ← ENNReal.ofReal_add (sub_nonneg.mpr (retained_le_one D G positive a))
          (by rw [← coordinate_sum]; exact Finset.sum_nonneg fun b _ =>
            Finset.sum_nonneg fun j _ => coordinate_nonneg D G positive a b j),
        sub_add_cancel, ENNReal.ofReal_one])

/-- The complete candidate distribution computed on the retained mixed
density. The coordinate measurements act on the supplied work register;
the unretained mass produces failure. -/
def response (positive : 1 ≤ n) (a : Bits (F.width n)) : PMF (Option (Bits (F.width n))) :=
  (outcomes D G positive a).map (fun o => o.bind fun z => word D G positive z.2)

/-- Apply the native target-collision predicate to the physical response. -/
def measuredCollision (positive : 1 ≤ n) (a : Bits (F.width n)) : ℝ :=
  (((response D G positive a).map (accepts (F.targetHashGame.hash n D.decodedKey) a)) true).toReal

theorem measuredCollision_nonneg (positive : 1 ≤ n) (a : Bits (F.width n)) :
    0 ≤ measuredCollision D G positive a := ENNReal.toReal_nonneg

/-- For a matching key and target, every retained coordinate passes the
native collision test and the failure outcome rejects. -/
theorem measuredCollision_eq_retained (positive : 1 ≤ n) (a : Bits (F.width n))
    (matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash) :
    measuredCollision D G positive a = retainedMass D G positive a := by
  let hash : Bits (F.width n) → Message := F.shiftedHash n D.decodedKey
  have point (b : Bool) (j : Fin (dim G)) : (@ite ℝ≥0∞ (true = accepts hash a
        (word D G positive j)) (Classical.propDecidable _)
        (ENNReal.ofReal (coordinateMass D G positive a b j)) 0) =
      ENNReal.ofReal (coordinateMass D G positive a b j) := by
    by_cases zero : coordinateMass D G positive a b j = 0
    · simp [zero]
    · have valid : accepts hash a (word D G positive j) = true :=
        coordinate_valid D G positive a matching b j zero
      simp only [valid,ite_true]
  change ((((outcomes D G positive a).map
    (fun o => o.bind fun z => word D G positive z.2)).map (accepts hash a)) true).toReal = _
  rw [PMF.map_comp,PMF.map_apply,tsum_fintype,Fintype.sum_option,Fintype.sum_prod_type]
  have rejected : accepts hash a none = false := rfl
  simp only [Function.comp_apply,Option.bind_none,Option.bind_some,rejected,
    Bool.true_eq_false,ite_false,zero_add,outcomes,PMF.ofFintype_apply]
  have witnessed : (∑ b : Bool, ∑ j : Fin (dim G), @ite ℝ≥0∞
        (true = accepts hash a (word D G positive j)) (Classical.propDecidable _)
        (ENNReal.ofReal (coordinateMass D G positive a b j)) 0) =
      ∑ b : Bool, ∑ j : Fin (dim G), ENNReal.ofReal (coordinateMass D G positive a b j) :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => point b j
  refine (congrArg ENNReal.toReal witnessed).trans ?_
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => coordinate_nonneg D G positive a _ j)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg fun j _ => coordinate_nonneg D G positive a b j)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => coordinate_nonneg D G positive a b j),
    coordinate_sum]

/-- The arbitrary supplied physical dilation controls the actual selected
share gap. Purification is only used in the proof of the Born identities. -/
theorem squared_gap_le_measured_collision (negate : Bool) (positive : 1 ≤ n) (a : Bits (F.width n))
    (compression : G.initᴴ * G.accept * G.init = OpeningHybrid.effect test negate)
    (matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash) :
    let prob := fun measure => OpeningHybrid.probability
      (OpeningHybrid.share (R.restrictedTest n test) (schedule (K := K) (f := f)).copies.protocol n
        ((schedule (K := K) (f := f)).copies.honestOpening.shareLabels (R.restrictedTest n test) n)
        negate D.restrictedIndex measure)
    4 * (prob false - prob true)^2 ≤
      (test.challengeState (R.protocol (schedule (K := K) (f := f)).copies.protocol) n false).trace.re *
        measuredCollision D G positive a := by
  dsimp only
  let H := history D G
  have score (m : Bool) : ReflectedScore.acceptance H m = _ :=
    (acceptance D G negate m compression).trans (D.stopped_probability negate m).symm
  rw [← score false,← score true,ReflectedScore.difference,← alpha D G]
  have transition : H.transition ≤ measuredCollision D G positive a :=
    ((proofReadout D G positive).vector_bounds a).1.trans_eq ((retained_eq_mass D G positive a).trans
      (measuredCollision_eq_retained D G positive a matching).symm)
  have square := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |H.gap|) H.bound 2
  rw [Real.sq_sqrt (mul_nonneg H.alpha_nonneg H.transition_nonneg),mul_pow,sq_abs] at square
  exact (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using square : 4 * H.gap^2 ≤ _).trans
    (mul_le_mul_of_nonneg_left transition H.alpha_nonneg)

end Native

end
end OwfCommit.PhysicalReadout
