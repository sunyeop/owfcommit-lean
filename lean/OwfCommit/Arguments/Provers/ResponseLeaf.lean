import OwfCommit.Arguments.Provers.LocalScoreSum

/-! The terminal opening preparation for one prepared prover history.
Its Kraus operators call the local response and never consult a
distribution of histories or a posterior-state lookup. -/
namespace OwfCommit.NPResponseLeaf

open Matrix HamiltonianProtocol EdgeDephasing ResponseMeasurement
open ArgumentReduction ProverResponseLaw ProverInstruments RecordedConflict
open NPLocalResponse NPLocalOpening NPLocalScoreSum NPOpeningAttack
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

set_option allowUnsafeReducibility true in
attribute [local reducible] NPLocalOpening.recordedProgram ProverInstruments.Family.machines

open private OwfCommit.NPGraphPreparation.projector_selfAdjoint
  OwfCommit.NPGraphPreparation.projector_square OwfCommit.NPGraphPreparation.control_gram
  OwfCommit.NPGraphPreparation.scaled_gram OwfCommit.NPGraphPreparation.scaled_conjugation
  OwfCommit.NPGraphPreparation.place OwfCommit.NPGraphPreparation.place_iso
  OwfCommit.NPGraphPreparation.armWeight OwfCommit.NPGraphPreparation.arm_nonneg
  from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.ResponseMeasurement.proj_pos OwfCommit.ResponseMeasurement.proj_complement from OwfCommit.Quantum.ResponseMeasurement
open private OwfCommit.RecordedConflict.ControlProgram.reference from OwfCommit.Recording.RecordedConflict
open private OwfCommit.NPLocalOpening.programScore from OwfCommit.Arguments.Provers.LocalOpening
open private OwfCommit.NPLocalScoreSum.scoreOn_sum OwfCommit.NPLocalScoreSum.scoreOn_scale
  OwfCommit.NPLocalScoreSum.scoreOn_place OwfCommit.NPLocalScoreSum.patternScore
  OwfCommit.NPLocalScoreSum.pattern_sum OwfCommit.NPLocalScoreSum.score_zero from OwfCommit.Arguments.Provers.LocalScoreSum
open private OwfCommit.NPOpeningAttack.Preparation.liveIndex
  OwfCommit.NPOpeningAttack.Preparation.outputIndex
  OwfCommit.NPOpeningAttack.Preparation.channel_entry from OwfCommit.Arguments.Provers.OpeningAttack
open private OwfCommit.CircuitSoundness.trace_submatrix_le from OwfCommit.Arguments.Soundness.CircuitSoundness
open private OwfCommit.OpeningMixture.coords from OwfCommit.Opening.OpeningMixture

local notation "push" => CHVBranchTransport.embed

private theorem partition {w : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (label : Fin w → X) (keep : Fin w → Bool) (allow : X → Bool) :
    (∑ x, if allow x then selectionProjector (fun j => keep j && decide (label j = x)) else 0) =
      selectionProjector (fun j => keep j && allow (label j)) := by
  ext a b : 1
  rw [Matrix.sum_apply]
  by_cases same : a = b
  · subst b
    rw [Finset.sum_eq_single_of_mem (label a) (Finset.mem_univ _)]
    · cases ha : keep a <;> cases hc : allow (label a) <;> simp [selectionProjector,ha,hc]
    · intro x _ different
      cases allow x <;> simp [selectionProjector,Ne.symm different]
  · refine (Finset.sum_eq_zero (fun x _ => ?_)).trans ?_
    · cases allow x <;> simp [selectionProjector,Matrix.diagonal_apply_ne _ same]
    · simp [selectionProjector,Matrix.diagonal_apply_ne _ same]

private theorem pulled_residual {w d : ℕ} (V : Matrix (Fin w) (Fin d) ℂ) (gram : Vᴴ * V = 1)
    (keep : Fin w → Bool) : (1 - Vᴴ * selectionProjector keep * V).PosSemidef := by
  have h := (OwfCommit.ResponseMeasurement.proj_complement keep).conjTranspose_mul_mul_same V
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,gram] using h

private theorem filter_gram {w d : ℕ} (V : Matrix (Fin w) (Fin d) ℂ) (keep : Fin w → Bool) :
    (selectionProjector keep * V)ᴴ * (selectionProjector keep * V) = Vᴴ * selectionProjector keep * V := by
  rw [Matrix.conjTranspose_mul,OwfCommit.NPGraphPreparation.projector_selfAdjoint,Matrix.mul_assoc Vᴴ,
    ← Matrix.mul_assoc (selectionProjector keep),OwfCommit.NPGraphPreparation.projector_square,
    ← Matrix.mul_assoc Vᴴ]

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n : ℕ}

local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n

def coherentColumns (p : Prepared₀) {m : ℕ} (s : Fin m) (past : Fin s.val → Bool) :
    Matrix (Fin (workDim p)) (Fin p.quantum.1) ℂ :=
  coherentFilter p s past * responseColumns p false

theorem coherent_residual (p : Prepared₀) {m : ℕ} (s : Fin m) :
    (1 - ∑ past, (coherentColumns p s past)ᴴ * coherentColumns p s past).PosSemidef := by
  let L := responseLayout p m false
  let V := responseColumns p false
  let label (a : Fin (workDim p)) (j : Fin s.val) :=
    L.full.labels.measuredBit ⟨j.val,j.isLt.trans s.isLt⟩ a
  let keep (a : Fin (workDim p)) := L.flag P n false a && L.full.labels.present s a
  have gram (past : Fin s.val → Bool) :
      (coherentColumns p s past)ᴴ * coherentColumns p s past =
        Vᴴ * selectionProjector (fun a => keep a && decide (label a = past)) * V :=
    filter_gram V _
  have total := partition label keep (fun _ => true)
  simp only [ite_true,Bool.and_true] at total
  simp_rw [gram,← Matrix.sum_mul,← Matrix.mul_sum,total]
  exact pulled_residual V (responseColumns_gram p false) keep

private def programAt (p : Prepared₀) : Option (Edge p.graph.vertices) → ControlProgram P n
  | none => ⟨0,[],Fin.elim0,Fin.elim0,false,1⟩
  | some e => recordedProgram p e

private def recordedAt (p : Prepared₀) {m : ℕ} (s : Fin m) (pattern : Fin m → Bool)
    (edge : Option (Edge p.graph.vertices)) : Matrix (Fin (programAt p edge).controlDim) (Fin p.quantum.1) ℂ :=
  match edge with
  | none => 0
  | some e => if pattern s = false then recordedColumns p e pattern else 0

private theorem recorded_gram (p : Prepared₀) (edge : Edge p.graph.vertices) {m : ℕ}
    (pattern : Fin m → Bool) :
    (recordedColumns p edge pattern)ᴴ * recordedColumns p edge pattern =
      (responseColumns p false)ᴴ * recordedFilter p pattern * responseColumns p false := by
  let G := recordedProgram p edge
  let V := responseColumns p false
  let F := recordedFilter p pattern
  let B := Real.sqrt (1/2) • G.preparation
  have hB : Bᴴ * B = 1 := by
    have half : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    unfold B
    rw [OwfCommit.NPGraphPreparation.scaled_gram,← pow_two,Real.sq_sqrt (by norm_num),
      OwfCommit.NPGraphPreparation.control_gram,smul_add,← add_smul,half,one_smul]
  have columns : recordedColumns p edge pattern = B * (F * V) := by
    simp only [recordedColumns,B,F,V,G,Matrix.smul_mul]
  rw [columns]
  calc
    (B * (F * V))ᴴ * (B * (F * V)) = (F * V)ᴴ * (Bᴴ * B) * (F * V) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hB,Matrix.mul_one]
      exact filter_gram V _

/-- Every recorded pattern may be measured. The padded and true-edge
outcomes are assigned zero columns in the live register. -/
theorem recorded_residual (p : Prepared₀) {m : ℕ} (s : Fin m) (edge : Option (Edge p.graph.vertices)) :
    (1 - ∑ pattern, (recordedAt p s pattern edge)ᴴ * recordedAt p s pattern edge).PosSemidef := by
  cases edge with
  | none => simp [recordedAt,Matrix.PosSemidef.one]
  | some e =>
    let L := responseLayout p m false
    let V := responseColumns p false
    let read (a : Fin (workDim p)) (t : Fin m) := L.full.labels.measuredBit t a
    let keep := L.flag P n false
    have gram (pattern : Fin m → Bool) :
        (recordedAt p s pattern (some e))ᴴ * recordedAt p s pattern (some e) =
          Vᴴ * (if !(pattern s) then recordedFilter p pattern else 0) * V := by
      cases h : pattern s with
      | false => simpa only [recordedAt,h,ite_true,Bool.not_false,V] using recorded_gram p e pattern
      | true => simp only [recordedAt,h,Bool.true_eq_false,Bool.false_eq_true,Bool.not_true,ite_false,Matrix.conjTranspose_zero,
          Matrix.mul_zero,Matrix.zero_mul]
    have total := partition read keep (fun (pattern : Fin m → Bool) => !(pattern s))
    rw [Finset.sum_congr rfl (fun pattern _ => gram pattern),← Matrix.sum_mul,← Matrix.mul_sum]
    change (1 - Vᴴ * (∑ pattern : Fin m → Bool, if !(pattern s) then
      selectionProjector (fun a => keep a && decide (read a = pattern)) else 0) * V).PosSemidef
    rw [total]
    exact pulled_residual V (responseColumns_gram p false) _

private def edgeAt (p : Prepared₀) {m : ℕ} (s : Fin m) : Option (Edge p.graph.vertices) :=
  (edgeOrder p.graph.vertices)[s.val]?

private def coherentTest (p : Prepared₀) {m : ℕ} (s : Fin m) : OpeningTest :=
  let labels := (responseLayout p m false).full.labels
  let V := rotation p
  let keep := (responseLayout p m true).flag P n true
  { dim := workDim p
    transcript := labels.transcript s
    bit := labels.measuredBit s
    witness := labels.witness s
    state := 0
    effect := cycleEffect p m
    state_pos := Matrix.PosSemidef.zero
    trace_le_one := by simp
    effect_pos := (OwfCommit.ResponseMeasurement.proj_pos keep).conjTranspose_mul_mul_same V.val
    effect_le_one := by
      change (1 - V.valᴴ * selectionProjector keep * V.val).PosSemidef
      exact pulled_residual V.val (Unitary.coe_star_mul_self V) keep
    classical_state := by simp
    classical_effect := fun _ _ h => (h rfl).elim }

private def branches (p : Prepared₀) {m : ℕ} (s : Fin m) : Bool → OpeningTest
  | false => coherentTest p s
  | true => OwfCommit.RecordedConflict.ControlProgram.reference (programAt p (edgeAt p s))

local notation "weight" => OwfCommit.NPGraphPreparation.armWeight

private theorem weights_sum : (∑ b : Bool, weight b) = 1 := by
  rw [Fintype.sum_bool]
  norm_num [OwfCommit.NPGraphPreparation.armWeight]

/-- The two labeled output registers for the chosen edge on this history.
The state is supplied separately by the physical preparation. -/
def labels (p : Prepared₀) {m : ℕ} (s : Fin m) : OpeningTest :=
  OpeningMixture.mix (branches p s) weight OwfCommit.NPGraphPreparation.arm_nonneg weights_sum.le

set_option allowUnsafeReducibility true in
attribute [local reducible] labels OpeningMixture.mix programAt

private def rawRank {m : ℕ} (s : Fin m) : Bool → ℕ
  | false => Fintype.card (Fin s.val → Bool)
  | true => Fintype.card (Fin m → Bool)

private def raw (p : Prepared₀) {m : ℕ} (s : Fin m) :
    (b : Bool) → Fin (rawRank s b) → Matrix (Fin (branches p s b).dim) (Fin p.quantum.1) ℂ
  | false,k => coherentColumns p s ((Fintype.equivFin _).symm k)
  | true,k => recordedAt p s ((Fintype.equivFin _).symm k) (edgeAt p s)

private theorem raw_residual (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) :
    (1 - ∑ k, (raw p s b k)ᴴ * raw p s b k).PosSemidef := by
  cases b with
  | false =>
    change (1 - ∑ k : Fin (Fintype.card (Fin s.val → Bool)),
      (coherentColumns p s ((Fintype.equivFin _).symm k))ᴴ *
        coherentColumns p s ((Fintype.equivFin _).symm k)).PosSemidef
    rw [(Fintype.equivFin (Fin s.val → Bool)).symm.sum_comp
      (fun past => (coherentColumns p s past)ᴴ * coherentColumns p s past)]
    exact coherent_residual p s
  | true =>
    change (1 - ∑ k : Fin (Fintype.card (Fin m → Bool)),
      (recordedAt p s ((Fintype.equivFin _).symm k) (edgeAt p s))ᴴ *
        recordedAt p s ((Fintype.equivFin _).symm k) (edgeAt p s)).PosSemidef
    rw [(Fintype.equivFin (Fin m → Bool)).symm.sum_comp
      (fun pat => (recordedAt p s pat (edgeAt p s))ᴴ * recordedAt p s pat (edgeAt p s))]
    exact recorded_residual p s _

private abbrev Outcomes {m : ℕ} (s : Fin m) := Σ b : Bool, Fin (rawRank s b)

private def columns (p : Prepared₀) {m : ℕ} (s : Fin m) (a : Outcomes s) :
    Matrix (Fin (labels p s).dim) (Fin p.quantum.1) ℂ :=
  Real.sqrt (weight a.1) • (OwfCommit.NPGraphPreparation.place (branches p s) a.1 * raw p s a.1 a.2)

private theorem columns_gram (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) (k : Fin (rawRank s b)) :
    (columns p s ⟨b,k⟩)ᴴ * columns p s ⟨b,k⟩ = weight b • ((raw p s b k)ᴴ * raw p s b k) := by
  unfold columns
  rw [OwfCommit.NPGraphPreparation.scaled_gram,← pow_two,
    Real.sq_sqrt (OwfCommit.NPGraphPreparation.arm_nonneg b),Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (raw p s b k)ᴴ, OwfCommit.NPGraphPreparation.place_iso,Matrix.mul_one]

private theorem physical (p : Prepared₀) {m : ℕ} (s : Fin m) :
    (1 - ∑ a : Outcomes s, (columns p s a)ᴴ * columns p s a).PosSemidef := by
  rw [Fintype.sum_sigma]
  have each (b : Bool) :
      (∑ k : Fin (rawRank s b), (columns p s ⟨b,k⟩)ᴴ * columns p s ⟨b,k⟩) =
        weight b • ∑ k : Fin (rawRank s b), (raw p s b k)ᴴ * raw p s b k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => columns_gram p s b k
  rw [Finset.sum_congr rfl (fun b _ => each b)]
  have h := Matrix.posSemidef_sum (Finset.univ : Finset Bool) (fun b _ =>
    (raw_residual p s b).smul (OwfCommit.NPGraphPreparation.arm_nonneg b))
  simpa only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,weights_sum,one_smul] using h

/-- Run the two terminal arms on the supplied history. The residual
is what the physical channel sends to its rejection register. -/
def preparation (p : Prepared₀) {m : ℕ} (s : Fin m) : Preparation p.quantum.1 (labels p s).dim where
  rank := Fintype.card (Outcomes s)
  kraus k := columns p s ((Fintype.equivFin _).symm k)
  residual := by
    rw [(Fintype.equivFin (Outcomes s)).symm.sum_comp (fun a => (columns p s a)ᴴ * columns p s a)]
    exact physical p s

private theorem apply_eq (p : Prepared₀) {m : ℕ} (s : Fin m) (ρ : Operator p.quantum.1) :
    (preparation p s).apply ρ = ∑ a : Outcomes s, push (columns p s a) ρ := by
  change (∑ k : Fin (Fintype.card (Outcomes s)), push (columns p s ((Fintype.equivFin _).symm k)) ρ) = _
  exact (Fintype.equivFin (Outcomes s)).symm.sum_comp (fun a => push (columns p s a) ρ)

private theorem score_single (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) (k : Fin (rawRank s b))
    (measureBit : Bool) (ρ : Operator p.quantum.1) :
    scoreOn (labels p s) P n measureBit (push (columns p s ⟨b,k⟩) ρ) =
      weight b * scoreOn (branches p s b) P n measureBit (push (raw p s b k) ρ) := by
  let J := OwfCommit.NPGraphPreparation.place (branches p s) b
  let B := raw p s b k
  have scaled : push (columns p s ⟨b,k⟩) ρ = weight b • push (J * B) ρ := by
    change (Real.sqrt (weight b) • (J * B)) * ρ * (Real.sqrt (weight b) • (J * B))ᴴ = _
    rw [OwfCommit.NPGraphPreparation.scaled_conjugation,← pow_two,
      Real.sq_sqrt (OwfCommit.NPGraphPreparation.arm_nonneg b)]
    rfl
  rw [scaled,OwfCommit.NPLocalScoreSum.scoreOn_scale,← CHVBranchTransport.embed_embed J B]
  exact congrArg (weight b * ·) (OwfCommit.NPLocalScoreSum.scoreOn_place (branches p s) weight
    OwfCommit.NPGraphPreparation.arm_nonneg weights_sum.le P n b measureBit (push B ρ))

private theorem recorded_term (p : Prepared₀) {m : ℕ} (s : Fin m) (pat : Fin m → Bool)
    (edge : Option (Edge p.graph.vertices)) (measureBit : Bool) (ρ : Operator p.quantum.1) :
    scoreOn (OwfCommit.RecordedConflict.ControlProgram.reference (programAt p edge)) P n measureBit
        (push (recordedAt p s pat edge) ρ) =
      if pat s = false then edge.elim 0 (fun e => recordedScore p e pat measureBit ρ) else 0 := by
  cases edge with
  | none =>
    simp [scoreOn,recordedAt,CHVBranchTransport.embed,OwfCommit.NPLocalScoreSum.score_zero]
  | some e =>
    by_cases h : pat s = false
    · simp only [recordedAt,h,ite_true,Option.elim_some]
      rfl
    · simp only [recordedAt,h,Bool.true_eq_false,ite_false,scoreOn,CHVBranchTransport.embed,Matrix.zero_mul,
        OwfCommit.NPLocalScoreSum.score_zero]

private theorem coherent_score (p : Prepared₀) {m : ℕ} (s : Fin m) (measureBit : Bool) (ρ : Operator p.quantum.1) :
    (∑ k : Fin (rawRank s false), scoreOn (branches p s false) P n measureBit (push (raw p s false k) ρ)) =
      coherentTotal p s measureBit ρ := by
  change (∑ k : Fin (Fintype.card (Fin s.val → Bool)),
    coherentScore p s ((Fintype.equivFin _).symm k) measureBit ρ) = _
  exact (Fintype.equivFin (Fin s.val → Bool)).symm.sum_comp (fun past => coherentScore p s past measureBit ρ)

private theorem recorded_score (p : Prepared₀) {m : ℕ} (s : Fin m) (measureBit : Bool) (ρ : Operator p.quantum.1) :
    (∑ k : Fin (rawRank s true), scoreOn (branches p s true) P n measureBit (push (raw p s true k) ρ)) =
      recordedTotal p s measureBit ρ := by
  let F (pat : Fin m → Bool) := OwfCommit.NPLocalScoreSum.patternScore p s pat measureBit ρ
  have row (k : Fin (Fintype.card (Fin m → Bool))) :
      scoreOn (branches p s true) P n measureBit (push (raw p s true k) ρ) =
        F ((Fintype.equivFin _).symm k) :=
    recorded_term p s ((Fintype.equivFin _).symm k) (edgeAt p s) measureBit ρ
  exact (Finset.sum_congr rfl (fun k _ => row k)).trans
    (((Fintype.equivFin (Fin m → Bool)).symm.sum_comp F).trans
      (OwfCommit.NPLocalScoreSum.pattern_sum p s measureBit ρ))

/-- The local physical output has the original coherent and recorded
scores, with or without opening-bit measurement. -/
theorem score (p : Prepared₀) {m : ℕ} (s : Fin m) (measureBit : Bool) (ρ : Operator p.quantum.1) :
    scoreOn (labels p s) P n measureBit ((preparation p s).apply ρ) =
      (1/4 : ℝ) * coherentTotal p s measureBit ρ + (3/4 : ℝ) * recordedTotal p s measureBit ρ := by
  rw [apply_eq,Fintype.sum_sigma]
  let total (b : Bool) := ∑ k : Fin (rawRank s b), push (columns p s ⟨b,k⟩) ρ
  change scoreOn (labels p s) P n measureBit (∑ b, total b) = _
  refine (OwfCommit.NPLocalScoreSum.scoreOn_sum _ _ _ _ total).trans ?_
  rw [Fintype.sum_bool]
  have perArm (b : Bool) : scoreOn (labels p s) P n measureBit (total b) =
      weight b * ∑ k : Fin (rawRank s b), scoreOn (branches p s b) P n measureBit (push (raw p s b k) ρ) := by
    unfold total
    refine (OwfCommit.NPLocalScoreSum.scoreOn_sum _ _ _ _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => score_single p s b k measureBit ρ
  rw [perArm false,perArm true,add_comm]
  exact congrArg₂ (fun a b : ℝ => (1/4 : ℝ)*a + (3/4 : ℝ)*b)
    (coherent_score p s measureBit ρ) (recorded_score p s measureBit ρ)

private theorem fixed_transcript (p : Prepared₀) {m : ℕ} (s : Fin m) (a : Fin (labels p s).dim) :
    (labels p s).transcript a = ((edgeAt p s).map p.transcripts).getD [] := by
  let e := OwfCommit.OpeningMixture.coords (branches p s)
  have each (b : Bool) : ∀ j : Fin (branches p s b).dim,
      (branches p s b).transcript j = ((edgeAt p s).map p.transcripts).getD [] := by
    cases b with
    | false => intro j; rfl
    | true =>
      have recorded (q : Option (Edge p.graph.vertices)) (j : Fin (programAt p q).controlDim) :
          (OwfCommit.RecordedConflict.ControlProgram.reference (programAt p q)).transcript j =
            (q.map p.transcripts).getD [] := by cases q <;> rfl
      change ∀ j : Fin (programAt p (edgeAt p s)).controlDim,
        (OwfCommit.RecordedConflict.ControlProgram.reference (programAt p (edgeAt p s))).transcript j =
        ((edgeAt p s).map p.transcripts).getD []
      exact recorded _
  exact each (e a).1 (e a).2

private theorem preparation_trace {d e : ℕ} (B : Preparation d e) (ρ : State d) :
    (B.apply ρ.density).trace.re ≤ 1 := by
  let f : Fin e ↪ Fin (e+d) := ⟨OwfCommit.NPOpeningAttack.Preparation.liveIndex e d,
    fun _ _ h => Sum.inl.inj ((OwfCommit.NPOpeningAttack.Preparation.outputIndex e d).symm.injective h)⟩
  have state : B.apply ρ.density = (B.channel.apply ρ.density).submatrix f f := by
    ext i j : 1
    exact (OwfCommit.NPOpeningAttack.Preparation.channel_entry B ρ.density i j).symm
  rw [state]
  exact (OwfCommit.CircuitSoundness.trace_submatrix_le f (B.channel.apply_pos ρ.positive)).trans
    (by rw [OutputChannel.Channel.trace_apply,ρ.normalized]; simp)

/-- The opening test computed from the physical channel on the supplied
state, with the residual output assigned to rejection. -/
def test (p : Prepared₀) {m : ℕ} (s : Fin m) (ρ : State p.quantum.1) : OpeningTest :=
  { labels p s with
    state := (preparation p s).apply ρ.density
    state_pos := Matrix.posSemidef_sum _ (fun _ _ => ρ.positive.mul_mul_conjTranspose_same _)
    trace_le_one := preparation_trace (preparation p s) ρ
    classical_state := fun i j h => (h ((fixed_transcript p s i).trans (fixed_transcript p s j).symm)).elim }

theorem test_score (p : Prepared₀) {m : ℕ} (s : Fin m) (measureBit : Bool) (ρ : State p.quantum.1) :
    OpeningMixture.score (test p s ρ) P n measureBit =
      (1/4 : ℝ) * coherentTotal p s measureBit ρ.density + (3/4 : ℝ) * recordedTotal p s measureBit ρ.density := by
  rw [← openingTest_score]
  exact score p s measureBit ρ.density

variable {size : ℕ}
  (index : Fin size ≃ (before U D A P n).support) (m : ℕ)
  (capacity : NPResponseRegisters.Capacity index m) (positive : 0 < m)

/-- The local register can replace the original test on this history for
each of the two verification and bit-measurement scores. -/
theorem test_original_score (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : State (index i).val.quantum.1) :
    let L := NPResponseRegisters.length index m capacity positive
    let S := NativeResponseSectors.sectors index m
    OpeningMixture.score (test (index i).val s ρ) P n measureBit =
      scoreOn L.test P n measureBit
        ((NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L s) S i).apply ρ.density) :=
  (test_score (index i).val s measureBit ρ).trans
    (NPLocalScoreSum.atEdge_score index m capacity positive i s measureBit ρ.density).symm

section Live

variable (U A P n)

private def basisState (d : ℕ) (positive : 0 < d) : State d where
  density := selectionProjector (fun a => decide (a = ⟨0,positive⟩))
  positive := OwfCommit.ResponseMeasurement.proj_pos _
  normalized := by simp [selectionProjector,Matrix.trace,Matrix.diag]

private def liveRow (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d : ℕ} (positive : 0 < d) (c : U.Control A n) : Prepared₀ :=
  .live x G j t ⟨d,c,basisState d positive⟩

/-- The public opening labels and continuation effect for a live row. -/
def liveLabels (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d m : ℕ} (positive : 0 < d) (c : U.Control A n) (s : Fin m) : OpeningTest :=
  labels (liveRow U A P n x G j t positive c) s

/-- The live circuit depends on the classical row, selected slot, and
private register size. Its actual input state is supplied at execution. -/
def livePreparation (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d m : ℕ} (positive : 0 < d) (c : U.Control A n) (s : Fin m) :
    Preparation d (liveLabels U A P n x G j t positive c s).dim :=
  preparation (liveRow U A P n x G j t positive c) s

def liveTest (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d m : ℕ} (positive : 0 < d) (c : U.Control A n) (s : Fin m) (ρ : State d) : OpeningTest :=
  test (liveRow U A P n x G j t positive c) s ρ

private theorem live_recorded_total (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d m : ℕ} (c : U.Control A n) (σ τ : State d) (s : Fin m) (measureBit : Bool) (ρ : Operator d) :
    recordedTotal (.live x G j t ⟨d,c,σ⟩ : Prepared₀) s measureBit ρ =
      recordedTotal (.live x G j t ⟨d,c,τ⟩ : Prepared₀) s measureBit ρ := by
  let row (r : State d) : Prepared₀ := .live x G j t ⟨d,c,r⟩
  let arm (r : State d) (e : Edge G.vertices) :=
    ∑ pat ∈ Finset.univ.filter (fun pat : Fin m → Bool => pat s = false), recordedScore (row r) e pat measureBit ρ
  have eq : arm σ = arm τ := by
    funext e
    exact Finset.sum_congr rfl fun pat _ =>
      recordedScore_live_state_independent U A P n x G j t c σ τ e pat measureBit ρ
  exact congrArg (fun f : Edge G.vertices → ℝ => ((edgeOrder G.vertices)[s.val]?).elim 0 f) eq

theorem liveTest_score (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d m : ℕ} (positive : 0 < d) (c : U.Control A n) (σ : State d) (s : Fin m)
    (measureBit : Bool) (ρ : State d) :
    let p : Prepared₀ := .live x G j t ⟨d,c,σ⟩
    OpeningMixture.score (liveTest U A P n x G j t positive c s ρ) P n measureBit =
      (1/4 : ℝ) * coherentTotal p s measureBit ρ.density + (3/4 : ℝ) * recordedTotal p s measureBit ρ.density := by
  let p : Prepared₀ := .live x G j t ⟨d,c,σ⟩
  let q := liveRow U A P n x G j t positive c
  have ch : coherentTotal q s measureBit ρ.density = coherentTotal p s measureBit ρ.density := by
    exact Finset.sum_congr rfl fun past _ =>
      coherentScore_live_state_independent U A P n x G j t c (basisState d positive) σ s past measureBit ρ.density
  have re : recordedTotal q s measureBit ρ.density = recordedTotal p s measureBit ρ.density :=
    live_recorded_total U A P n x G j t c (basisState d positive) σ s measureBit ρ.density
  exact (test_score q s measureBit ρ).trans
    (congrArg₂ (fun a b : ℝ => (1/4 : ℝ)*a + (3/4 : ℝ)*b) ch re)

end Live

end
end OwfCommit.NPResponseLeaf
