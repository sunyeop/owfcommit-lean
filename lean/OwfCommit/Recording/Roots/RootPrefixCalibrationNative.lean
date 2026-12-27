import OwfCommit.Recording.Roots.RootPrefixCalibration
import OwfCommit.Recording.Roots.RootCycleActive
import OwfCommit.Recording.Roots.RootScheduledSetup

/-! Root rates on the actual two retained banks follow from a normalized
local bound for the installed active CMSZ circuit. -/
namespace OwfCommit.RootPrefixCalibrationNative

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open SourceRootReadout PublicHashKey HeavyWorkspaceSender RetainedWorkspace CompilerTarget
open RootPrefixCalibration RootRepairGate FreshRootSetup FreshRootPrefix
open scoped Classical ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false

open private OwfCommit.GroupedRepair.prob from OwfCommit.Recording.GroupedRepair
open private OwfCommit.RecorderRepairCost.prefixBlock_pos from OwfCommit.Recording.RecorderRepairCost
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.FreshRootSetup.slots OwfCommit.FreshRootSetup.native from OwfCommit.Recording.Roots.FreshRootSetup
open private OwfCommit.PublicModel.J OwfCommit.PublicModel.s OwfCommit.PublicModel.copy from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.FreshRootPrefix.Mask OwfCommit.FreshRootPrefix.innerProgram
  OwfCommit.FreshRootPrefix.programDecider OwfCommit.FreshRootPrefix.measuredPrefixes from OwfCommit.Recording.Roots.FreshRootPrefix
open private OwfCommit.PublicRepairSchedule.maskLaw OwfCommit.PublicRepairSchedule.candidates
  OwfCommit.PublicRepairSchedule.root from OwfCommit.Binding.Reduction.PublicRepairSchedule
open private OwfCommit.RootRepairBound.atMask OwfCommit.RootRepairBound.oneSet from OwfCommit.Recording.Roots.RootRepairBound
open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder
open private OwfCommit.FreshRootProgram.readLift OwfCommit.FreshRootProgram.restrict from OwfCommit.Recording.Roots.FreshRootProgram
open private OwfCommit.RootRepairGate.asProjection OwfCommit.RootRepairGate.asProjection_op
  OwfCommit.RootRepairGate.localRead_projector from OwfCommit.Recording.Roots.RootRepairGate

private theorem programDecider_gate {C Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] {m : ℕ}
    {P : C → Plan Ω E A m} {base target : DecidableEq A}
    (R : @RecorderRepairCost.Program C Ω E A _ _ _ base m P) (c : C) (ω : Ω) :
    @RecorderRepairCost.Program.gate C Ω E A _ _ _ target m P
      (@OwfCommit.FreshRootPrefix.programDecider C Ω E A _ _ _ m P base target R) c ω =
    @RecorderRepairCost.Program.gate C Ω E A _ _ _ base m P R c ω := by
  cases Subsingleton.elim base target
  rfl

private theorem programDecider_read {C Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] {m : ℕ}
    {P : C → Plan Ω E A m} {base target : DecidableEq A}
    (R : @RecorderRepairCost.Program C Ω E A _ _ _ base m P) (c : C) (ω : Ω) :
    @RecorderRepairCost.Program.read C Ω E A _ _ _ target m P
      (@OwfCommit.FreshRootPrefix.programDecider C Ω E A _ _ _ m P base target R) c ω =
    @RecorderRepairCost.Program.read C Ω E A _ _ _ base m P R c ω := by
  cases Subsingleton.elim base target
  rfl

private theorem programDecider_fix {C Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] {m : ℕ}
    {P : C → Plan Ω E A m} {base target : DecidableEq A}
    (R : @RecorderRepairCost.Program C Ω E A _ _ _ base m P) (c : C) (ω : Ω) (e : E) (M : Operator m) :
    @RecorderRepairCost.Program.fix C Ω E A _ _ _ target m P
      (@OwfCommit.FreshRootPrefix.programDecider C Ω E A _ _ _ m P base target R) c ω e M =
    @RecorderRepairCost.Program.fix C Ω E A _ _ _ base m P R c ω e M := by
  cases Subsingleton.elim base target
  rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : Setup I f n h sign k) (b : ℕ)

private abbrev Comp := Fin (OwfCommit.PublicModel.J I f n)
private abbrev Rep := Fin (OwfCommit.PublicModel.s I f n)

local notation "slots₀" => (OwfCommit.FreshRootSetup.slots I f n k)
local notation "N₀" => (OwfCommit.FreshRootSetup.native I f n h sign G.circuit G.reflects)
local notation "base" => (HeavyCommonWorkspace.atPrefix N₀ none)
local notation "Q" => (G.input b).native.recorder
local notation "X" => (G.input b)
local notation "anchor" => (OwfCommit.HeavyOperationalRecorder.anchor I f (X).circuit n h (X).reflects sign (X).factory (X).blank k)
local notation "bank" => (HeavyBankSize.capacity I f n (Q).T)
local notation "O₀" => (Layout.product G.circuit.output (retainedCount base slots₀ G.rootRef))
local notation "L₀" => (retainedLayout base slots₀ G.rootRef)
local notation "B₀" => (retainedBlank base slots₀ G.rootRef G.rootReference)
local notation "O₁" => (Layout.product (X).circuit.output (retainedCount anchor bank (X).ref))
local notation "L₁" => (retainedLayout anchor bank (X).ref)
local notation "B₁" => (retainedBlank anchor bank (X).ref (X).reference)
local notation "W" => (Q).W
local notation "N" => (PublicRepairSchedule.nativeCutoff (Q) k)
local notation "maskLaw" => OwfCommit.PublicRepairSchedule.maskLaw (Q)
local notation "candidates" => OwfCommit.PublicRepairSchedule.candidates (Q)
local notation "rootPlan" => OwfCommit.PublicRepairSchedule.root (Q)

variable (c : Comp (I := I) (f := f) (n := n)) (j : Rep (I := I) (f := f) (n := n))
  (m : OwfCommit.FreshRootPrefix.Mask G b)

local notation "i" => (OwfCommit.PublicModel.copy (n := n) I f c j)
local notation "mode" => (CommonPhysicalRoot.select I f G.circuit n i m.transcript m.packet m.control)
local notation "J" => (HeavyCommonWorkspace.atPrefix N₀ mode)
local notation "active" => (RootRepairGate.active J slots₀ G.rootRef)
local notation "work" => (RootRepairGate.working J)
local notation "inner" => (OwfCommit.FreshRootPrefix.innerProgram G i m.transcript m.packet m.control)
local notation "plan" => (fun _ : Unit => OwfCommit.RootRepairBound.atMask I f (Q).circuit n rootPlan i m)
local notation "nativeProgram" => (RootRepairBound.nativeProgram I f (Q).circuit n h rootPlan c i sign m (wiring G b c j m))
local notation "label" => (GroupedRepair.group (OwfCommit.RecorderRepairCost.keep (candidates c j m)))
local notation "sets" => (OwfCommit.RootRepairBound.oneSet (candidates c j m))
local notation "smallE" => (effect I f n h sign c i G.circuit m.transcript m.packet m.control)
local notation "wideEst" => (((plan) ()).estimate)
local notation "innerEst" => (HeavyHistoryWorkspace.liftEstimate J slots₀ G.rootRef (G.estimate mode _))

abbrev trialAt := J
abbrev estimateAt := G.estimate mode
abbrev candidatesAt := candidates c j m

def nativeGuess : Instrument Bool (G.circuit.memory * InstrumentDilation.workspace J) :=
  instrument work (guess I f n h sign c i G.circuit m.transcript m.packet m.control)

/-- The installed local repair is tested against the native guessing
effect lifted onto the active data and root work. -/
def groupedAt (value : G.Estimate → ℝ) (tol : ℝ) (fuel : ℕ) (ω : G.Outcome) (ρ : Operator (work).dim) : ℝ :=
  ∑ e : G.Estimate, ∑ y : Option (Option (Bits (F.width n))),
    OpeningHybrid.born smallE ((work).reduce (localBranch J (G.estimate mode) value tol fuel label y ω e
      (branchOperator (activeEstimate J (G.estimate mode) ω) e ρ)))

def beforeAt (ρ : Operator (work).dim) : ℝ := OpeningHybrid.born smallE ((work).reduce ρ)

def finalAt (ω : G.Outcome) (ρ : Operator (work).dim) : ℝ :=
  ∑ e : G.Estimate, beforeAt G b c j m (branchOperator (activeEstimate J (G.estimate mode) ω) e ρ)

private def project (ρ : JointOperator (Q).circuit.memory 1) : Operator (work).dim := (active).reduce ((L₁).reduce (reduced ρ))

/-- Identifies the repair installed in this context without comparing
any probabilities or asking for a bound on a transcript-dependent state. -/
abbrev Installed (value : G.Estimate → ℝ) (tol : ℝ) (fuel : ℕ) :=
  G.repair mode = callback J slots₀ G.rootRef (G.estimate mode) value tol fuel G.rootReference

theorem nativeGuess_score (ρ : Operator (work).dim) :
    RecorderRepairCost.success (nativeGuess G b c j m) (unitReference ρ) = beforeAt G b c j m ρ := by
  let L := work
  let K := guess I f n h sign c i G.circuit m.transcript m.packet m.control
  have trace (D : ℕ) (A : Instrument Bool D) (x : Operator D) :
      RecorderRepairCost.success A (unitReference x) = (branchOperator A true x).trace.re :=
    congrArg (fun M : JointOperator D 1 => M.trace.re) (unitReference_branch A true x) |>.trans
      (congrArg Complex.re (OwfCommit.SourceRootReadout.trace_unitReference _))
  calc
    _ = (branchOperator (instrument L K) true ρ).trace.re := trace _ _ _
    _ = ((L.reduce (branchOperator (instrument L K) true ρ)).trace).re :=
      congrArg Complex.re (L.reduce_trace _).symm
    _ = (branchOperator K true (L.reduce ρ)).trace.re :=
      congrArg (fun M : Operator G.circuit.memory => M.trace.re) (reduce_branch L K true ρ)
    _ = RecorderRepairCost.success K (unitReference (L.reduce ρ)) := (trace _ _ _).symm
    _ = _ := (native_score I f n h sign c i G.circuit m.transcript m.packet m.control
      (unitReference (L.reduce ρ))).trans (congrArg (OpeningHybrid.born smallE) (unit_reduce (L.reduce ρ)))

set_option maxHeartbeats 950000 in
private theorem actual_before (ω : G.Outcome) (ρ : Operator (Q).circuit.memory) (pos : ρ.PosSemidef) :
    RecorderRepairCost.success ((nativeProgram).guess () ω) (unitReference ρ) =
    beforeAt G b c j m ((active).reduce ((L₁).reduce ρ)) := by
  let small := (L₁).reduce ρ
  have first := native_score_lift I f n h sign c i (X).circuit m.transcript m.packet m.control (L₁) (O₁) (B₁) ρ pos
  have second := binaryEffect_reduce I f n h sign c i G.circuit m.transcript m.packet m.control (L₀) (O₀) (B₀)
    small ((L₁).reduce_pos ρ pos)
  refine first.trans (second.trans ?_)
  exact congrArg (OpeningHybrid.born smallE) (sender_reduce J slots₀ G.rootRef small)

set_option maxHeartbeats 1100000 in
private theorem actual_estimate (ω : G.Outcome) (e : G.Estimate) (ρ : Operator (Q).circuit.memory) :
    (active).reduce ((L₁).reduce (branchOperator ((wideEst) ω) e ρ)) =
      branchOperator (activeEstimate J (G.estimate mode) ω) e ((active).reduce ((L₁).reduce ρ)) := by
  change (active).reduce ((L₁).reduce (branchOperator
    (instrument (L₁) (HeavyHistoryWorkspace.liftEstimate J slots₀ G.rootRef (G.estimate mode ω))) e ρ)) = _
  have outer := reduce_branch (L₁) (HeavyHistoryWorkspace.liftEstimate J slots₀ G.rootRef (G.estimate mode ω)) e ρ
  have eq := estimate_grouped_eq J slots₀ G.rootRef (G.estimate mode) ω
  exact (congrArg (active).reduce outer).trans
    (by erw [eq]; exact reduce_branch (active) (activeEstimate J (G.estimate mode) ω) e ((L₁).reduce ρ))

set_option maxHeartbeats 1100000 in
private theorem actual_final (ω : G.Outcome) (ρ : Operator (Q).circuit.memory) (pos : ρ.PosSemidef) :
    (∑ e : G.Estimate, RecorderRepairCost.success ((nativeProgram).guess () ω)
      (((wideEst) ω).branch e (unitReference ρ))) = finalAt G b c j m ω ((active).reduce ((L₁).reduce ρ)) := by
  unfold finalAt
  apply Finset.sum_congr rfl
  intro e _
  have step := unitReference_branch ((wideEst) ω) e ρ
  erw [step]
  exact (actual_before G b c j m ω _ (branchOperator_pos _ _ pos)).trans
    (congrArg (beforeAt G b c j m) (actual_estimate G b c j m ω e ρ))

set_option maxHeartbeats 1600000 in
private theorem actual_grouped (value : G.Estimate → ℝ) (tol : ℝ) (fuel : ℕ)
    (installed : Installed G b c j m value tol fuel) (ω : G.Outcome) (ρ : Operator (Q).circuit.memory)
    (pos : ρ.PosSemidef) :
    RecorderRepairCost.groupedSuccess (nativeProgram) (sets) () ω (unitReference ρ) =
      groupedAt G b c j m value tol fuel ω ((active).reduce ((L₁).reduce ρ)) := by
  let U := HeavySlotRotation.fixedForward J slots₀ G.rootRef
  let read := label ∘ HeavyPhysicalRoot.read J slots₀ G.rootRef
  let repair := HeavyPhysicalRoot.fix J slots₀ G.rootRef (G.repair mode) ω
  unfold RecorderRepairCost.groupedSuccess groupedAt
  apply Finset.sum_congr rfl
  intro e _
  unfold GroupedRepair.score OwfCommit.GroupedRepair.prob
  apply Finset.sum_congr rfl
  intro y _
  let σ := branchOperator ((wideEst) ω) e ρ
  have step := unitReference_branch ((wideEst) ω) e ρ
  erw [step,repaired_unit]
  have wires : (nativeProgram).gate () ω = HeavyWorkspaceReflection.unitary (L₁) U ∧
      ((label) ∘ (nativeProgram).read () ω) = OwfCommit.FreshRootProgram.readLift (L₁) read ∧
      (∀ M, (nativeProgram).fix () ω e M = instrument (L₁)
        (repair e (OwfCommit.FreshRootProgram.restrict (L₁) (B₁) M))) := by
    unfold RootRepairBound.nativeProgram FreshRootPrefix.wiring FreshRootProgram.retained
    dsimp only
    unfold OwfCommit.FreshRootPrefix.innerProgram
    let phys := FreshRootProgram.physical J slots₀ G.rootRef (G.prepare mode)
      (G.estimate mode) (G.repair mode) (fun _ => TrialDilation.halt false G.circuit.memory)
    refine ⟨?_,?_,?_⟩
    · exact congrArg (HeavyWorkspaceReflection.unitary (L₁)) (programDecider_gate phys () ω)
    · exact congrArg (fun r => label ∘ OwfCommit.FreshRootProgram.readLift (L₁) r)
        (programDecider_read phys () ω)
    · intro M
      exact congrArg (instrument (L₁)) (programDecider_fix phys () ω e
        (OwfCommit.FreshRootProgram.restrict (L₁) (B₁) M))
  let innerOp := repairedOperator U read (repair e) y ((L₁).reduce σ)
  let outerOp := repairedOperator ((nativeProgram).gate () ω) ((label) ∘ (nativeProgram).read () ω)
    ((nativeProgram).fix () ω e) y σ
  have outer_r : (L₁).reduce outerOp = innerOp := by
    unfold outerOp innerOp
    have fixes : (nativeProgram).fix () ω e = _ := funext wires.2.2
    erw [wires.1,wires.2.1,fixes]
    exact repaired_reduce (L₁) (B₁) U read (repair e) y σ
  have inner_r : (L₀).reduce innerOp = (work).reduce
      (localBranch J (G.estimate mode) value tol fuel label y ω e
        (branchOperator (activeEstimate J (G.estimate mode) ω) e ((active).reduce ((L₁).reduce ρ)))) := by
    let raw := HeavyHistoryWorkspace.liftEstimate J slots₀ G.rootRef (G.estimate mode ω)
    have est : (L₁).reduce σ = branchOperator raw e ((L₁).reduce ρ) := reduce_branch _ raw e ρ
    have channel : innerOp = groupedDensity J slots₀ G.rootRef (G.estimate mode) value tol fuel G.rootReference
        label y ω e (branchOperator raw e ((L₁).reduce ρ)) := by
      unfold innerOp repair groupedDensity
      erw [est, installed, repaired_unit]
      rfl
    exact (congrArg (L₀).reduce channel).trans (cycle_grouped_reduce J slots₀ G.rootRef (G.estimate mode)
      value tol fuel G.rootReference label y ω e ((L₁).reduce ρ))
  have outer_pos : outerOp.PosSemidef := repairedOperator_pos _ _ _ _ (branchOperator_pos _ _ pos)
  have score₁ := native_score_lift I f n h sign c i (X).circuit m.transcript m.packet m.control
    (L₁) (O₁) (B₁) outerOp outer_pos
  have score₂ := binaryEffect_reduce I f n h sign c i G.circuit m.transcript m.packet m.control (L₀) (O₀) (B₀)
    ((L₁).reduce outerOp) ((L₁).reduce_pos outerOp outer_pos)
  exact score₁.trans (score₂.trans (congrArg (OpeningHybrid.born smallE) ((congrArg (L₀).reduce outer_r).trans inner_r)))

/-- The last estimate is a read of the same normalized active score. -/
theorem finalAt_scores (ω : G.Outcome) (ρ : Operator (work).dim) :
    finalAt G b c j m ω ρ = ∑ e : G.Estimate,
      RecorderRepairCost.success (nativeGuess G b c j m)
        ((activeEstimate J (G.estimate mode) ω).branch e (unitReference ρ)) := by
  unfold finalAt
  refine Finset.sum_congr rfl (fun e _ => ?_)
  exact ((congrArg (RecorderRepairCost.success (nativeGuess G b c j m))
    (unitReference_branch (activeEstimate J (G.estimate mode) ω) e ρ)).trans
    (nativeGuess_score G b c j m _)).symm

set_option maxHeartbeats 900000 in
/-- The active score of the physical branch uses the coarse measured projector
and the same finite CMSZ repair as the local normalized experiment. -/
theorem groupedAt_scores (value : G.Estimate → ℝ) (tol : ℝ) (fuel : ℕ) (ω : G.Outcome)
    (ρ : Operator (work).dim) :
    groupedAt G b c j m value tol fuel ω ρ =
      ∑ e : G.Estimate, GroupedRepair.score (TrialDilation.forward J) (localRead J label)
        (fun M => workingRepair J (G.estimate mode) value tol fuel ω e
          (OwfCommit.RootRepairGate.asProjection M))
        (nativeGuess G b c j m) ((activeEstimate J (G.estimate mode) ω).branch e (unitReference ρ)) := by
  unfold groupedAt
  apply Finset.sum_congr rfl
  intro e _
  unfold GroupedRepair.score OwfCommit.GroupedRepair.prob
  apply Finset.sum_congr rfl
  intro y _
  let E := activeEstimate J (G.estimate mode) ω
  let U := TrialDilation.forward J
  let read := localRead J label
  let fix := fun M => workingRepair J (G.estimate mode) value tol fuel ω e
          (OwfCommit.RootRepairGate.asProjection M)
  let σ := branchOperator E e ρ
  let τ := repairedOperator U read fix y σ
  change beforeAt G b c j m (localBranch J (G.estimate mode) value tol fuel label y ω e σ) =
    RecorderRepairCost.success (nativeGuess G b c j m)
      (GroupedRepair.repaired U read fix y (E.branch e (unitReference ρ)))
  have step := (congrArg (GroupedRepair.repaired U read fix y) (unitReference_branch E e ρ)).trans
    (repaired_unit U read fix y σ)
  refine Eq.trans ?_ ((congrArg (RecorderRepairCost.success (nativeGuess G b c j m)) step).trans
    (nativeGuess_score G b c j m τ)).symm
  have same := OwfCommit.RootRepairGate.asProjection_op
    (UniformEstimateRepair.damage U read y)
  erw [OwfCommit.RootRepairGate.localRead_projector J label y] at same
  have sameOp : localBranch J (G.estimate mode) value tol fuel label y ω e σ = repairedOperator U read fix y σ := by
    unfold localBranch repairedOperator fix
    erw [same]
  exact congrArg (beforeAt G b c j m) sameOp

private theorem unitReference_reduced {q : ℕ} (ρ : JointOperator q 1) :
    unitReference (reduced ρ) = ρ := by
  ext ⟨a,u⟩ ⟨b,v⟩ : 1
  have hu : u = 0 := Subsingleton.elim _ _
  have hv : v = 0 := Subsingleton.elim _ _
  subst u v
  simp [reduced,unitReference]

private theorem reduced_scale {q r : ℕ} (ρ : JointOperator q r) (a : ℝ) :
    reduced (a • ρ) = a • reduced ρ := by
  ext x y : 1
  simp only [reduced,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.smul_apply,Finset.smul_sum]

theorem cycle_nonneg (s cutoff : ℕ) : 0 ≤ PublicRepairSchedule.cycle (s+2) cutoff := by
  unfold PublicRepairSchedule.cycle PublicRepairSchedule.failure
    PublicRepairSchedule.δ PublicRepairSchedule.η
  positivity

set_option maxHeartbeats 1000000 in
/-- At every positive native stopped prefix, trace-preserving reduction and
normalization suffice to apply the active local CMSZ rate. -/
theorem cyclePrefix (value : G.Estimate → ℝ) (tol : ℝ) (fuel : ℕ)
    (installed : Installed G b c j m value tol fuel)
    (cycle : ∀ ω (σ : State (work).dim),
      beforeAt G b c j m σ.density - groupedAt G b c j m value tol fuel ω σ.density ≤
        PublicRepairSchedule.cycle ((candidates c j m).card+2) N)
    (round : Fin ((Q).W-1)) (t : Fin 1) (u : Unit) (ω : G.Outcome)
    (history : History G.Estimate (Bits (F.width n)) round.val) :
    let ρ := RecorderRepairCost.prefixBlock (RootRepairBound.checkpoint m.state) (plan) round.val t u ω history
    0 < ρ.trace.re → RecorderRepairCost.success ((nativeProgram).guess u ω) ρ -
      RecorderRepairCost.groupedSuccess (nativeProgram) (sets) u ω ρ ≤
      PublicRepairSchedule.cycle ((candidates c j m).card+2) N * ρ.trace.re := by
  intro ρ mass
  have hp : ρ.PosSemidef := OwfCommit.RecorderRepairCost.prefixBlock_pos
    (RootRepairBound.checkpoint m.state) (plan) round.val t u ω history
  refine activeCycle (nativeProgram) (sets) (fun _ => project G b c j m)
    (fun _ _ => beforeAt G b c j m) (fun _ => groupedAt G b c j m value tol fuel)
    ?_ ?_ ?_ ?_ ?_ (fun _ _ => PublicRepairSchedule.cycle ((candidates c j m).card+2) N)
    (fun _ => cycle) u ω ρ hp mass
  · intro _ τ p
    exact (active).reduce_pos _ ((L₁).reduce_pos _ (reduced_pos τ p))
  · intro _ τ
    exact ((active).reduce_trace _).trans (((L₁).reduce_trace _).trans (reduced_trace τ))
  · intro _ τ a
    exact (congrArg ((active).reduce ∘ (L₁).reduce) (reduced_scale τ a)).trans
      ((congrArg (active).reduce ((L₁).reduce_smul a (reduced τ))).trans ((active).reduce_smul a _))
  · intro u' ω' τ p
    cases u'
    exact (congrArg (RecorderRepairCost.success ((nativeProgram).guess () ω')) (unitReference_reduced τ).symm).trans
      (actual_before G b c j m ω' _ (reduced_pos τ p))
  · intro u' ω' τ p
    cases u'
    exact (congrArg (RecorderRepairCost.groupedSuccess (nativeProgram) (sets) () ω') (unitReference_reduced τ).symm).trans
      (actual_grouped G b c j m value tol fuel installed ω' _ (reduced_pos τ p))

end
end OwfCommit.RootPrefixCalibrationNative
