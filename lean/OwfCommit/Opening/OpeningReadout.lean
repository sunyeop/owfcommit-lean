import OwfCommit.Circuits.Realization.CompilerReadout
import OwfCommit.Binding.CompilerOpeningHybrid
import OwfCommit.Binding.NativeHybrid
import OwfCommit.Opening.OpeningEffectDilation

/-! Identify a native first-branch readout with the selected share of an
actual opening experiment on one classical transcript row. -/
namespace OwfCommit.OpeningReadout

open TwoPhaseCommitment CompilerTarget Matrix
open scoped Classical ComplexOrder MatrixOrder Kronecker InnerProductSpace
noncomputable section

structure Row (A : Schedule) (R : PublicStop.Rule) (n : ℕ)
    (i : Fin (A.copies.count n)) (test : OpeningTest) where
  transcript : Transcript
  transcript_eq : ∀ j, test.transcript j = transcript
  normal : A.normal n = true
  head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth
  header : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n transcript i) = some head
  first : head.second = false
  seed : Bits (A.setup n).seedWidth
  mask : Bool
  packet : (A.setup n).recordedBranch1Mask (r₁ := A.firstRounds n) (A.copies.readCopy n transcript i) =
    some (seed,mask)

private def system {d p : ℕ} (j : Fin (d*p)) : Fin d := (finProdFinEquiv.symm j).1

private theorem lifted_select {d p : ℕ} (pick : Fin d → Bool) (v : OpeningSpace (d*p))
    (j : Fin (d*p)) :
    RewindCircuit.clm (RewindCircuit.extend p (EdgeDephasing.selectionProjector pick)) v j =
      if pick (system j) then v j else 0 := by
  have diagonal : RewindCircuit.extend p (EdgeDephasing.selectionProjector pick) =
      EdgeDephasing.selectionProjector (pick ∘ (system : Fin (d*p) → Fin d)) := by
    rw [RewindCircuit.extend, Matrix.reindex_apply, EdgeDephasing.selectionProjector,
      ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    ext a b : 1
    by_cases eq : a = b
    · subst b
      simp [EdgeDephasing.selectionProjector, system]
    · have diff : finProdFinEquiv.symm a ≠ (finProdFinEquiv.symm b : Fin d × Fin p) :=
        fun same => eq (finProdFinEquiv.symm.injective same)
      rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ diff, EdgeDephasing.selectionProjector,
        Matrix.diagonal_apply_ne _ eq]
  rw [diagonal]
  change (Matrix.diagonal (fun k : Fin (d*p) => if pick (system k) then (1 : ℂ) else 0) *ᵥ
    WithLp.ofLp v) j = _
  rw [Matrix.mulVec_diagonal]
  cases pick (system j) <;> simp

namespace Row

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
    {test : OpeningTest} (D : Row A R n i test)

private abbrev publicProto := R.protocol A.copies.protocol
private abbrev labels := A.copies.honestOpening.shareLabels test n

def shareIndex : Fin (labels (A := A) (n := n) (test := test)).length :=
  ⟨(A.copies.pair n i).1.val, by
    rw [HonestOpeningRealization.shareLabels_length]
    change _ < if A.normal n then A.copies.componentsPred n + 1 else 1
    rw [D.normal]
    simpa only [ite_true] using (A.copies.pair n i).1.isLt⟩

def accepted (j : Fin test.dim) : Bool :=
  (publicProto (A := A) (R := R)).verify n D.transcript (test.bit j) (test.witness j)

def label (j : Fin test.dim) : Option (Bool × Bits (A.inputPred n+1)) :=
  CompilerReadout.reveal A R n i D.transcript (test.bit j) (test.witness j)

theorem label_bit {j : Fin test.dim} {b : Bool} {x : Bits (A.inputPred n+1)}
    (read : D.label j = some (b,x)) :
    (labels (A := A) (n := n) (test := test)).get D.shareIndex j = b := by
  obtain ⟨valid,word,key,seed,y,mask,wordEq,decoded⟩ := CompilerReadout.reveals_valid read
  have raw := (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨word',copy,wordEq',decoded',_,share,_⟩ :=
    A.copies.verified_copy_share n D.normal D.transcript (test.bit j) (test.witness j) raw i
  have words := Option.some.inj (wordEq'.symm.trans wordEq)
  subst word'
  have copies : copy = .branch1 b key seed x y mask := Option.some.inj (decoded'.symm.trans decoded)
  subst copy
  let reads (k : Fin (if A.copies.normal n then A.copies.componentsPred n+1 else 1))
      (q : Fin test.dim) :=
    ((A.copies.decode n (test.transcript q) (test.witness q)).map
      (fun data => data.shareVector k)).getD false
  let index : Fin (List.ofFn reads).length := D.shareIndex
  change ((List.ofFn reads).get index) j = b
  rw [List.get_ofFn]
  unfold reads
  rw [D.transcript_eq j]
  cases hd : A.copies.decode n D.transcript (test.witness j) with
  | none => simp [hd] at share
  | some data =>
    simp only [hd, Option.bind_some] at share
    have bound : (A.copies.pair n i).1.val < (if A.copies.normal n then A.copies.componentsPred n+1 else 1) := by
      change (A.copies.pair n i).1.val < (if A.normal n then A.copies.componentsPred n+1 else 1)
      rw [D.normal]
      exact (A.copies.pair n i).1.isLt
    rw [List.getElem?_ofFn, dite_eq_left bound] at share
    exact Option.some.inj share

theorem label_some {j : Fin test.dim} (h : D.accepted j = true) :
    ∃ b x, D.label j = some (b,x) := by
  unfold accepted at h
  exact CompilerReadout.reveal_complete D.normal h D.header D.first

theorem label_none {j : Fin test.dim} (h : D.accepted j = false) : D.label j = none := by
  simp [label,CompilerReadout.reveal,show
    (publicProto (A := A) (R := R)).verify n D.transcript (test.bit j) (test.witness j) = false from h]

/-- The actual verified share sector, after the preceding phase flips. -/
def pick (b : Bool) (j : Fin test.dim) : Bool :=
  D.accepted j && ((labels (A := A) (n := n) (test := test)).get D.shareIndex j == b)

theorem pick_eq (b : Bool) (j : Fin test.dim) :
    (D.label j).any (fun z => z.1 == b) = D.pick b j := by
  cases ok : D.accepted j with
  | false => simp [D.label_none ok,pick,ok]
  | true =>
    obtain ⟨bit,x,h⟩ := D.label_some ok
    simp [h,pick,ok,D.label_bit h]

def selected (measure : Bool) : Operator test.dim :=
  OpeningHybrid.selectedState (labels (A := A) (n := n) (test := test)) D.shareIndex
    (test.challengeState (publicProto (A := A) (R := R)) n false) measure

def restrictedIndex : Fin (A.copies.honestOpening.shareLabels (R.restrictedTest n test) n).length :=
  D.shareIndex

/-- The same state appears when the stopped attack is represented by
restriction to the grammar-valid blocks of the padded verifier. -/
theorem selected_stopped (measure : Bool) :
    D.selected measure =
      OpeningHybrid.selectedState (A.copies.honestOpening.shareLabels (R.restrictedTest n test) n)
        D.restrictedIndex ((R.restrictedTest n test).challengeState A.copies.protocol n false) measure := by
  rw [R.challenge_restricted]
  rfl

theorem selected_pos (measure : Bool) : (D.selected measure).PosSemidef :=
  OpeningHybrid.selected_pos _ _ _ (OpeningHybrid.verified_pos _ _ _) _

theorem selected_trace (measure : Bool) :
    (D.selected measure).trace = (test.challengeState (publicProto (A := A) (R := R)) n false).trace :=
  OpeningHybrid.selected_trace _ _ _ _

private theorem phase_zero {d : ℕ} (bs : List (Fin d → Bool)) (j : ℕ) (ρ : Operator d)
    {a b : Fin d} (zero : ρ a b = 0) : OpeningHybrid.phaseBefore bs j ρ a b = 0 := by
  induction bs generalizing j ρ with
  | nil => exact zero
  | cons bit bs ih =>
    cases j with
    | zero => exact zero
    | succ j =>
      apply ih
      simp [XorHybrid.phaseFlip, zero]

private theorem coherent_zero (a b : Fin test.dim)
    (illegal : (D.accepted a && D.accepted b) = false) : D.selected false a b = 0 := by
  apply phase_zero
  change (if (publicProto (A := A) (R := R)).verify n (test.transcript a) (test.bit a) (test.witness a) &&
    (publicProto (A := A) (R := R)).verify n (test.transcript b) (test.bit b) (test.witness b) &&
    (!false || (test.bit a == test.bit b)) then test.state a b else 0) = 0
  rw [D.transcript_eq a, D.transcript_eq b]
  change (if (D.accepted a && D.accepted b) && (!false || (test.bit a == test.bit b))
    then test.state a b else 0) = 0
  simp [illegal]

theorem selected_measured :
    D.selected true = ∑ b : Bool, EdgeDephasing.selection (D.pick b) (D.selected false) := by
  change XorHybrid.dephase _ (D.selected false) = _
  rw [EdgeDephasing.dephase_eq_sum_selection]
  apply Finset.sum_congr rfl
  intro b _
  ext a c : 1
  by_cases legal : (D.accepted a && D.accepted c) = true
  · obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp legal
    simp [EdgeDephasing.selection,pick,ha,hc]
  · have illegal := Bool.eq_false_iff.mpr legal
    simp [EdgeDephasing.selection,D.coherent_zero a c illegal]

def purified : OpeningSpace (test.dim * test.dim) :=
  RewindCircuit.purify (D.selected false) (D.selected_pos false)

theorem purified_subnormalized : ‖D.purified‖^2 ≤ 1 := by
  have norm := RewindCircuit.norm_purified_action (1 : Operator test.dim) (D.selected false) (D.selected_pos false)
  simp only [RewindCircuit.extend_one, RewindCircuit.clm_one, one_apply_eq_self,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at norm
  change ‖D.purified‖^2 = _ at norm
  rw [norm,D.selected_trace]
  exact OpeningHybrid.verified_trace _ _ _

private def basisBit (j : Fin (test.dim * test.dim)) := test.bit (system j)
private def basisWitness (j : Fin (test.dim * test.dim)) := test.witness (system j)
private def basisLabel (j : Fin (test.dim * test.dim)) := D.label (system j)

/-- The branch-one readout uses the purification of the original coherent
challenge, with the same verified witness labels on every reference slice. -/
def readout (accept : Submodule ℂ (OpeningSpace (test.dim * test.dim))) :
    Readout (fun x : Bits (A.inputPred n+1) =>
      (A.primitives n).targetHash (List.ofFn D.head.key) (List.ofFn x)) :=
  CompilerReadout.firstReadout A R n i D.transcript basisBit basisWitness accept
    D.purified D.head D.header D.seed D.mask D.packet D.purified_subnormalized

theorem readout_state (accept : Submodule ℂ (OpeningSpace (test.dim * test.dim))) (b : Bool) :
    (D.readout accept).history.state b = RewindCircuit.clm
      (RewindCircuit.extend test.dim (EdgeDephasing.selectionProjector (D.pick b))) D.purified := by
  apply (WithLp.equiv 2 (Fin (test.dim * test.dim) → ℂ)).injective
  funext j
  change (if (D.basisLabel j).any (fun z => z.1 == b) then D.purified j else 0) =
    (RewindCircuit.clm (RewindCircuit.extend test.dim (EdgeDephasing.selectionProjector (D.pick b))))
      D.purified j
  rw [lifted_select,basisLabel,D.pick_eq]

theorem sector_mass (accept : Submodule ℂ (OpeningSpace (test.dim * test.dim))) (b : Bool) :
    ‖(D.readout accept).history.state b‖^2 =
      (EdgeDephasing.selection (D.pick b) (D.selected false)).trace.re := by
  have norm := congrArg (fun v : OpeningSpace (test.dim * test.dim) => ‖v‖^2)
    (D.readout_state accept b)
  refine norm.trans ?_
  change ‖RewindCircuit.clm (RewindCircuit.extend test.dim (EdgeDephasing.selectionProjector (D.pick b)))
    (RewindCircuit.purify (D.selected false) (D.selected_pos false))‖^2 = _
  rw [RewindCircuit.norm_purified_action, ← EdgeDephasing.selection_eq_conjugation]

/-- No verification or transcript weight is renormalized on the row. -/
theorem verified_mass (accept : Submodule ℂ (OpeningSpace (test.dim * test.dim))) :
    (D.readout accept).history.alpha =
      (test.challengeState (publicProto (A := A) (R := R)) n false).trace.re := by
  rw [ReflectedHistory.alpha,D.sector_mass,D.sector_mass, ← Complex.add_re, ← Matrix.trace_add]
  have measured := D.selected_measured
  rw [Fintype.sum_bool] at measured
  rw [add_comm, ← measured, D.selected_trace]

private theorem coherent_kept : EdgeDephasing.selection D.accepted (D.selected false) = D.selected false := by
  ext j k : 1
  cases keep : (D.accepted j && D.accepted k)
  · simp [EdgeDephasing.selection,keep,D.coherent_zero j k keep]
  · simp [EdgeDephasing.selection,keep]

/-- The purified state projected to the specified coordinates of the
original opening register. -/
def projected (p : Fin test.dim → Bool) : OpeningSpace (test.dim * test.dim) :=
  RewindCircuit.clm (RewindCircuit.extend test.dim (EdgeDephasing.selectionProjector p)) D.purified

theorem projected_entry (p : Fin test.dim → Bool) (j : Fin (test.dim * test.dim)) :
    D.projected p j = if p (system j) then D.purified j else 0 :=
  lifted_select p D.purified j

theorem projected_add :
    D.projected (D.pick false) + D.projected (D.pick true) = D.projected D.accepted := by
  apply (WithLp.equiv 2 (Fin (test.dim * test.dim) → ℂ)).injective
  funext j
  change D.projected (D.pick false) j + D.projected (D.pick true) j = D.projected D.accepted j
  simp only [D.projected_entry,pick]
  have split (ok bit : Bool) (z : ℂ) :
      (if ok && (bit == false) then z else 0) + (if ok && (bit == true) then z else 0) =
        if ok then z else 0 := by cases ok <;> cases bit <;> simp
  exact split _ _ _

private theorem projected_born (effect : Operator test.dim) (pos : effect.PosSemidef)
    (p : Fin test.dim → Bool) :
    (⟪D.projected p, (RewindCircuit.clm (RewindCircuit.extend test.dim effect)) (D.projected p)⟫_ℂ).re =
      OpeningHybrid.born effect (EdgeDephasing.selection p (D.selected false)) := by
  let root := CFC.sqrt effect
  let select := EdgeDephasing.selectionProjector p
  have gram : rootᴴ * root = effect := by
    have self : rootᴴ = root := (CFC.sqrt_nonneg effect).posSemidef.isHermitian.eq
    rw [self, ← RewindCircuit.sqrt_factor effect pos, self]
  let gate := RewindCircuit.clm (RewindCircuit.extend test.dim root)
  have action (v : OpeningSpace (test.dim * test.dim)) :
      (RewindCircuit.clm (RewindCircuit.extend test.dim effect)) v = gate.adjoint (gate v) := by
    rw [← gram, RewindCircuit.extend_mul, RewindCircuit.extend_adjoint,
      RewindCircuit.clm_mul, RewindCircuit.clm_adjoint]
    rfl
  rw [action,ContinuousLinearMap.adjoint_inner_right]
  change RCLike.re ⟪gate (D.projected p), gate (D.projected p)⟫_ℂ = _
  rw [inner_self_eq_norm_sq]
  change ‖RewindCircuit.clm (RewindCircuit.extend test.dim root)
    (RewindCircuit.clm (RewindCircuit.extend test.dim select)
      (RewindCircuit.purify (D.selected false) (D.selected_pos false)))‖^2 = _
  rw [← ContinuousLinearMap.comp_apply, ← RewindCircuit.clm_mul, ← RewindCircuit.extend_mul,
    RewindCircuit.norm_purified_action, EdgeDephasing.selection_eq_conjugation, OpeningHybrid.born]
  congr 1
  calc
    ((root * select) * D.selected false * (root * select)ᴴ).trace =
        (root * (select * D.selected false * selectᴴ) * rootᴴ).trace := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = (effect * (select * D.selected false * selectᴴ)).trace := by
      rw [Matrix.trace_mul_cycle,gram]

theorem pure_coherent_born (effect : Operator test.dim) (pos : effect.PosSemidef) :
    (⟪D.projected D.accepted,
      (RewindCircuit.clm (RewindCircuit.extend test.dim effect)) (D.projected D.accepted)⟫_ℂ).re =
        OpeningHybrid.born effect (D.selected false) := by
  rw [D.projected_born effect pos D.accepted,D.coherent_kept]

theorem pure_measured_born (effect : Operator test.dim) (pos : effect.PosSemidef) :
    (∑ b : Bool, (⟪D.projected (D.pick b),
      (RewindCircuit.clm (RewindCircuit.extend test.dim effect)) (D.projected (D.pick b))⟫_ℂ).re) =
        OpeningHybrid.born effect (D.selected true) := by
  rw [D.selected_measured]
  simp only [D.projected_born effect pos,OpeningHybrid.born,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

theorem stopped_probability (negate measure : Bool) :
    OpeningHybrid.probability (OpeningHybrid.share (R.restrictedTest n test) A.copies.protocol n
      (A.copies.honestOpening.shareLabels (R.restrictedTest n test) n) negate D.restrictedIndex measure) =
        OpeningHybrid.born (OpeningHybrid.effect test negate) (D.selected measure) := by
  rw [OpeningHybrid.probability_share,D.selected_stopped]
  rfl

private abbrev PureDim := test.dim * test.dim
private def railBasis (j : Fin (PureDim (test := test) * 2)) : Fin (PureDim (test := test)) :=
  (finProdFinEquiv.symm j).1

private theorem oriented_pos (negate : Bool) : (OpeningHybrid.effect test negate).PosSemidef := by
  cases negate
  · exact test.effect_pos
  · exact test.effect_le_one

private theorem oriented_complement (negate : Bool) : (1 - OpeningHybrid.effect test negate).PosSemidef := by
  cases negate
  · exact test.effect_le_one
  · simpa [OpeningHybrid.effect] using test.effect_pos

private def liftedEffect (negate : Bool) : Operator (PureDim (test := test)) :=
  RewindCircuit.extend test.dim (OpeningHybrid.effect test negate)

private def dilatedVector : OpeningSpace (PureDim (test := test) * 2) :=
  OpeningEffectDilation.lift _ D.purified

private theorem dilatedVector_subnormalized : ‖D.dilatedVector‖^2 ≤ 1 := by
  simpa only [dilatedVector,LinearIsometry.norm_map] using D.purified_subnormalized

/-- Readout with an orthogonal acceptance projection for the original
opening effect. The ancillary rail retains the same witness labels. -/
def dilatedReadout (negate : Bool) :
    Readout (fun x : Bits (A.inputPred n+1) =>
      (A.primitives n).targetHash (List.ofFn D.head.key) (List.ofFn x)) :=
  CompilerReadout.firstReadout A R n i D.transcript
    (basisBit ∘ railBasis) (basisWitness ∘ railBasis)
    (OpeningEffectDilation.accept (liftedEffect (test := test) negate))
    D.dilatedVector D.head D.header D.seed D.mask D.packet D.dilatedVector_subnormalized

theorem dilated_state (negate b : Bool) :
    (D.dilatedReadout negate).history.state b = OpeningEffectDilation.lift _ (D.projected (D.pick b)) := by
  apply (WithLp.equiv 2 (Fin (PureDim (test := test) * 2) → ℂ)).injective
  funext j
  obtain ⟨⟨a,rail⟩,rfl⟩ := finProdFinEquiv.surjective j
  change (if (D.basisLabel (railBasis (finProdFinEquiv (a,rail)))).any (fun z => z.1 == b)
    then (OpeningEffectDilation.lift _ D.purified) (finProdFinEquiv (a,rail)) else 0) =
      (OpeningEffectDilation.lift _ (D.projected (D.pick b))) (finProdFinEquiv (a,rail))
  rw [OpeningEffectDilation.lift_apply, OpeningEffectDilation.lift_apply, D.projected_entry]
  simp only [railBasis, Equiv.symm_apply_apply, basisLabel, D.pick_eq]
  by_cases zero : rail = 0 <;> simp [zero]

theorem dilated_mass (negate : Bool) :
    (D.dilatedReadout negate).history.alpha =
      (test.challengeState (publicProto (A := A) (R := R)) n false).trace.re := by
  have norm (b : Bool) := congrArg (fun v : OpeningSpace (PureDim (test := test) * 2) => ‖v‖^2)
    (D.dilated_state negate b)
  simp only [LinearIsometry.norm_map] at norm
  have plain (b : Bool) : ‖(D.readout ⊥).history.state b‖^2 = ‖D.projected (D.pick b)‖^2 :=
    congrArg (fun v : OpeningSpace (PureDim (test := test)) => ‖v‖^2) (D.readout_state ⊥ b)
  change ‖(D.dilatedReadout negate).history.state false‖^2 +
    ‖(D.dilatedReadout negate).history.state true‖^2 = _
  calc
    _ = ‖(D.readout ⊥).history.state false‖^2 + ‖(D.readout ⊥).history.state true‖^2 :=
      congrArg₂ (· + ·) ((norm false).trans (plain false).symm) ((norm true).trans (plain true).symm)
    _ = _ := D.verified_mass ⊥

theorem dilated_score (negate measure : Bool) :
    ReflectedScore.acceptance (D.dilatedReadout negate).history measure =
        OpeningHybrid.born (OpeningHybrid.effect test negate) (D.selected measure) := by
  let effect := OpeningHybrid.effect test negate
  let extended := liftedEffect (test := test) negate
  let accept := OpeningEffectDilation.accept extended
  let lift := OpeningEffectDilation.lift (PureDim (test := test))
  have psd : extended.PosSemidef :=
    OpeningEffectDilation.extend_posSemidef _ (oriented_pos (test := test) negate)
  have no : (1-extended).PosSemidef :=
    OpeningEffectDilation.extend_complement_posSemidef _ (oriented_complement (test := test) negate)
  have score (v : OpeningSpace (PureDim (test := test))) :
      ‖accept.starProjection (lift v)‖^2 = (⟪v, RewindCircuit.clm extended v⟫_ℂ).re :=
    OpeningEffectDilation.norm_sq_starProjection extended psd no v
  let state (b : Bool) : OpeningSpace (PureDim (test := test) * 2) :=
    (D.dilatedReadout negate).history.state b
  have state_eq (b : Bool) : state b = lift (D.projected (D.pick b)) := D.dilated_state negate b
  cases measure
  · change ‖accept.starProjection (state false + state true)‖^2 = _
    rw [state_eq false,state_eq true,← map_add,D.projected_add,score]
    exact D.pure_coherent_born effect (oriented_pos negate)
  · change ‖accept.starProjection (state false)‖^2 + ‖accept.starProjection (state true)‖^2 = _
    rw [state_eq false,state_eq true,score,score,add_comm]
    exact (Fintype.sum_bool _).symm.trans (D.pure_measured_born effect (oriented_pos negate))

/-- Both reflected test probabilities are the original stopped attack's
selected-share probabilities on this transcript. -/
theorem dilated_probability (negate measure : Bool) :
    ReflectedScore.acceptance (D.dilatedReadout negate).history measure =
      OpeningHybrid.probability (OpeningHybrid.share (R.restrictedTest n test) A.copies.protocol n
        (A.copies.honestOpening.shareLabels (R.restrictedTest n test) n) negate D.restrictedIndex measure) :=
  (D.dilated_score negate measure).trans (D.stopped_probability negate measure).symm

end Row

namespace Row

section Native
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {K : ProtocolGrid.KeyWire F} {f : FunctionFamily d}
    {R : PublicStop.Rule} {n : ℕ} {i : Fin ((ProtocolGrid.schedule K f).copies.count n)}
    {test : OpeningTest} (D : Row (ProtocolGrid.schedule K f) R n i test)

private abbrev schedule := ProtocolGrid.schedule K f

def decodedKey : F.targetHashGame.Key n :=
  K.read n ((Equiv.cast (congrArg Bits (ProtocolGrid.keyWidth K f n))) D.head.key)

/-- The dilated readout in the native TCR game's bit-string coordinates. -/
def native (positive : 1 ≤ n) (negate : Bool) : Readout (F.targetHashGame.hash n D.decodedKey) :=
  CompilerReadout.nativeReadout K f positive R i D.transcript
    (basisBit ∘ railBasis) (basisWitness ∘ railBasis)
    (OpeningEffectDilation.accept (liftedEffect (test := test) negate))
    D.dilatedVector D.dilatedVector_subnormalized D.head D.header D.seed D.mask D.packet

/-- A matching target bounds the square of the actual signed share gap by
the native target-collision success times the original valid mass. -/
theorem squared_share_gap_le_native_collision (positive : 1 ≤ n) (negate : Bool) (a : Bits (F.width n))
    (matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash) :
    let prob := fun measure => OpeningHybrid.probability
      (OpeningHybrid.share (R.restrictedTest n test) (schedule (K := K) (f := f)).copies.protocol n
        ((schedule (K := K) (f := f)).copies.honestOpening.shareLabels (R.restrictedTest n test) n)
        negate D.restrictedIndex measure)
    4 * (prob false - prob true)^2 ≤
      (test.challengeState (R.protocol (schedule (K := K) (f := f)).copies.protocol) n false).trace.re *
        probability (((D.native positive negate).read a).map (accepts (F.targetHashGame.hash n D.decodedKey) a)) := by
  dsimp only
  rw [← D.dilated_probability negate false, ← D.dilated_probability negate true,
    ReflectedScore.difference, ← D.dilated_mass negate]
  let H := (D.dilatedReadout negate).history
  have collision : H.transition ≤
      probability (((D.native positive negate).read a).map (accepts (F.targetHashGame.hash n D.decodedKey) a)) :=
    CompilerReadout.native_collision K f positive R i D.transcript
      (basisBit ∘ railBasis) (basisWitness ∘ railBasis)
      (OpeningEffectDilation.accept (liftedEffect (test := test) negate))
      D.dilatedVector D.dilatedVector_subnormalized D.head D.header D.seed D.mask D.packet D.first a matching
  have bounded := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |H.gap|) H.bound 2
  rw [Real.sq_sqrt (mul_nonneg H.alpha_nonneg H.transition_nonneg), mul_pow, sq_abs] at bounded
  exact (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using bounded : 4 * H.gap^2 ≤ _).trans
    (mul_le_mul_of_nonneg_left collision H.alpha_nonneg)

end Native
end Row

end
end OwfCommit.OpeningReadout
