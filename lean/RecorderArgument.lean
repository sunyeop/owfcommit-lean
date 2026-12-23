import TreeArgument
import SourceRootReadout
import SourceRepairCost
import RecorderReadoutEncoding
import RecorderFreshWorkspace

/-! Recording in the binding reduction for the serialized tree protocol.
All root controls are selected from the source prefix at the stopping time.
The two probabilities supplied to the compiler and the inverter are the
stopped live root event and the forced source-pair experiment. -/
namespace OwfCommit.RecorderArgument

open ClassicalInteraction RecorderInstrument RecorderMarginals SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder RecordingCoverage
open Matrix
open Filter ArgumentReduction ArgumentTheorem VerifiedSimulation
open scoped Classical ComplexOrder
noncomputable section

structure Machines where
  dim : ℕ
  reference : ℕ
  outputs : ℕ
  block : Instrument (Fin outputs) dim
  sites : ℕ
  paddedPred : ℕ
  pad : sites ≤ paddedPred + 1
  slotsPred : ℕ
  estimates : ℕ
  seedsPred : ℕ
  indices : ℕ
  fingerprints : ℕ
  Image : Type
  source : Operations sites (paddedPred+1) (Padded block) estimates (seedsPred+1) indices fingerprints Image
  start : Memory (Padded block)
  gate : source.lookahead = paddedGate block
  roots : ℕ
  values : ℕ
  labels : ℕ
  witnesses : ℕ
  wire : Fin labels ↪ List Bool
  string : Fin witnesses → Fin labels
  label : Fin roots × Option (Fin witnesses) → Option (Fin outputs)
  represent : Fin outputs → Option (Fin (Padded block))
  layout : RecordLayout block source represent
  estimate : Instrument (Option (Fin estimates)) dim

namespace Machines
variable (M : Machines)
def forget : Option (Fin M.witnesses) → Option (Fin M.labels) := Option.map M.string
abbrev T := M.slotsPred + 1
abbrev Label := SourceLabel M.T (M.paddedPred+1) M.estimates (M.seedsPred+1) M.indices M.fingerprints
abbrev Prefix := SourceMemory (M.paddedPred+1) (Padded M.block) M.estimates (M.seedsPred+1) M.indices M.fingerprints
abbrev Log := Kernel.Log (padded := M.paddedPred+1)
  (Outcome := SourceOutcome M.estimates (M.seedsPred+1) M.indices M.fingerprints)
abbrev Control := Bool × M.Log
abbrev Tape := SourcePath (SourceOutcome M.estimates (M.seedsPred+1) M.indices M.fingerprints) M.T (M.paddedPred+1)
abbrev Path (W : ℕ) := DecoratedRootPath M.Label (Fin M.roots) (Fin M.values)
  (Fin M.labels) (Fin M.witnesses) M.T W
def before (c : M.Label) : M.Prefix := M.source.kernel.logged.before (M.start,[]) c.2.1 c.2.2 c.1
def alive (c : M.Label) := (M.before c).1.alive
def control (c : M.Label) : M.Control := ((M.before c).1.alive,(M.before c).2)
def sourceRun := M.source.sourceRecording M.start M.T (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) M.pad
def decode := decodeRecorded M.source (fun z => (M.label z).bind M.represent)
def leaves : LeafTest M.Label (Fin (Padded M.block)) M.sites := recordedLeafTest M.source M.start
end Machines

structure Execution (M : Machines) where
  density : M.Prefix → JointOperator M.dim M.reference
  positive : ∀ p, (density p).PosSemidef
  normalized : ∀ p, (density p).trace = 1
  sourceGuess : Instrument Bool (Padded M.block)
  root : Bool → Instrument (Fin M.roots) M.dim
  estimate : Bool → Fin M.roots → Instrument (Fin M.values) M.dim
  unitary : Bool → Fin M.roots → Matrix.unitaryGroup (Fin M.dim) ℂ
  read : Bool → Fin M.roots → Fin M.dim → Option (Fin M.witnesses)
  fix : Bool → Fin M.roots → Fin M.values → Operator M.dim → Instrument Unit M.dim
  guess : Bool → Fin M.roots → Instrument Bool M.dim
  candidates : M.Control → Fin M.roots → Finset (Fin M.labels)
  shape : M.Control → Fin M.roots → ThresholdTree (Fin M.sites)

namespace Execution
variable {M : Machines} (E : Execution M)
def sourceScore (p : M.Prefix) : ℝ :=
  if p.1.alive then (SourceStopExecution.Quantum.law E.sourceGuess p.1.state true).toReal else 0
def afterEstimate (_ : M.Log) (_ : Fin M.estimates) (σ : ProverInstruments.State (Padded M.block)) : ℝ :=
  (SourceStopExecution.Quantum.law E.sourceGuess σ true).toReal
def plan := RecorderRepairCost.basisPlan (E.root ∘ M.alive) (E.estimate ∘ M.alive)
  (E.unitary ∘ M.alive) (E.read ∘ M.alive) M.forget (E.fix ∘ M.alive)
def program : RecorderRepairCost.Program E.plan :=
  RecorderRepairCost.Program.ofBasis _ _ _ _ _ _ (E.guess ∘ M.alive)
def fine (c : M.Label) := fineBasisTrial (E.unitary (M.alive c)) (E.read (M.alive c))
def Q := sourceCheckpoints (T := M.T) M.source.kernel.logged (M.start,[])
  E.density E.positive
def candidates' := E.candidates ∘ M.control
def rootWeight (h : M.Label × Fin M.roots) : ℝ :=
  (∑ t : Fin M.T, (((E.plan h.1).root.branch h.2 (E.Q.block t h.1)).trace.re)) / (M.T : ℝ)
def rootList (h : M.Label × Fin M.roots) := (E.candidates' h.1 h.2).map M.wire
def listAt {W : ℕ} (z : M.Path W) := E.candidates' z.1.2.1 z.1.2.2.1
def tree {W : ℕ} (z : M.Path W) := E.shape (M.control z.1.2.1) z.1.2.2.1
def weight {W : ℕ} (z : M.Path W) := decoratedWeight E.Q E.plan E.fine M.forget z
theorem rootMarginal (W : ℕ) (g : M.Label × Fin M.roots → ℝ) :
    (∑ z : M.Path W, E.weight z * g (z.1.2.1,z.1.2.2.1)) = ∑ h, E.rootWeight h * g h := by
  calc
    _ = RecorderRepairCost.atRoot E.Q E.plan (fun c ω ρ => g (c,ω) * ρ.trace.re) :=
      (RecorderRepairCost.atRoot_rate_eq_decorated E.Q E.plan (fun c ω => g (c,ω)) W E.fine M.forget).symm
    _ = _ := by
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [RecorderRepairCost.atRoot,rootWeight,div_mul_eq_mul_div,
        Finset.sum_mul,← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun t _ => mul_comm _ _))
theorem weight_nonneg {W : ℕ} (z : M.Path W) : 0 ≤ E.weight z :=
  mul_nonneg (liveWeight_nonneg E.Q (fun c => (E.plan c).virtual W) z.1)
    (Finset.prod_nonneg fun j _ => fineConditional_nonneg E.Q E.plan E.fine M.forget z.1 j (z.2 j))
theorem weight_total (W : ℕ) : (∑ z : M.Path W, E.weight z) = 1 := by
  change (∑ z : M.Path W, decoratedWeight E.Q E.plan E.fine M.forget z) = 1
  rw [RecorderRepairCost.decorated_total]
  have sum (t : Fin M.T) : (∑ c, (E.Q.block t c).trace.re) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simpa only [Q,sourceCheckpoints,Checkpoints.ofWeighted,ite_true,Matrix.trace_smul,
        E.normalized,Complex.real_smul,smul_eq_mul,mul_one,Complex.ofReal_re] using
        M.source.kernel.logged.pathWeight_sum (T := M.T) (M.start,[]) (Nat.zero_lt_succ _)
    · intro u _ h
      simp [Q,sourceCheckpoints,Checkpoints.ofWeighted,h]
    · simp
  simp [sum]
  positivity
theorem refines (c : M.Label) : RefinesTrial (r := M.reference) (E.plan c) (E.fine c) M.forget := by
  apply refinesTrial_of_trace
  intro ω ρ a
  have h := Plan.ofBasisTrials_trial_trace (E.root (M.alive c)) (E.estimate (M.alive c))
    (E.unitary (M.alive c)) (E.read (M.alive c)) M.forget
    (fun u e v => E.fix (M.alive c) u e (GroupedRepair.projector (E.unitary (M.alive c) u)
      (M.forget ∘ E.read (M.alive c) u) v)) ω a ρ
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : M.forget x = a <;> simp [hx,fine]
def missing (W : ℕ) [NeZero W] := RecorderFirstOccurrence.missingMass E.Q E.plan W
end Execution

/-- The padded source and the root backend implement the same local channels on
the initialized state. No stopping-time average occurs in these obligations. -/
structure Readout {M : Machines} (E : Execution M) (W : ℕ) [NeZero W] : Prop where
  probe : ∀ (c : M.Label), 0 < M.source.kernel.logged.pathWeight (M.start,[]) c.2 → ∀ y,
    ((readout (fineProbe (W := W) E.plan E.fine c) M.label).branch y
       (E.density (M.before c))) =
    ((terminalProbe M.estimate M.block (M.before c).1.alive).branch y
       (E.density (M.before c)))
  estimate : ∀ (c : M.Label), 0 < M.source.kernel.logged.pathWeight (M.start,[]) c.2 →
    (M.before c).1.alive = true → ∀ e : Fin M.estimates,
    branchOperator M.source.estimate (some e) (M.before c).1.state.density =
      initialBlock M.block (branchOperator M.estimate (some e) (reduced (E.density (M.before c))))

open RecorderFreshWorkspace in
/-- The real programs serialize the outcomes of a single lookahead chosen before
source recording begins. Each successful estimate has access to a fresh spare. -/
structure Wiring {M : Machines} (E : Execution M) (W : ℕ) [NeZero W] where
  transcripts : ℕ
  rootCode : Option (Fin transcripts) ≃ Fin M.roots
  outputCode : (Fin transcripts × Option (Fin M.witnesses)) ≃ Fin M.outputs
  fixedPlan : Plan (Fin transcripts) (Fin M.values) (Fin M.labels) M.dim
  fixedFine : Fin transcripts → Instrument (Option (Fin M.witnesses)) M.dim
  dummy : Fin M.values
  labels : ∀ ω x, M.label (rootCode ω,x) = (RecorderCommonProbe.label (ω,x)).map outputCode
  live : ∀ (c : M.Label), 0 < M.source.kernel.logged.pathWeight (M.start,[]) c.2 → ∀ ω x,
    ((fineProbe (W := W) E.plan E.fine c).branch (rootCode ω,x) (E.density (M.before c))) =
    ((RecorderCommonProbe.liveProbe M.estimate fixedPlan fixedFine W dummy (M.alive c)).branch
      (ω,x) (E.density (M.before c)))
  common : ∀ (c : M.Label), 0 < M.source.kernel.logged.pathWeight (M.start,[]) c.2 → ∀ v e,
    M.block.branch (outputCode v) (M.estimate.branch (some e) (E.density (M.before c))) =
    (RecorderCommonProbe.common fixedPlan fixedFine W).branch v
      (M.estimate.branch (some e) (E.density (M.before c)))
  dataEstimate : ∀ e (σ : Operator (Padded M.block)),
    branchOperator M.source.estimate (some e) σ =
      branchOperator (estimateOnData M.block M.estimate) (some e) σ
  spare : ∀ (c : M.Label), 0 < M.source.kernel.logged.pathWeight (M.start,[]) c.2 →
    M.alive c = true → ∃ (r : ℕ) (σ : Matrix (Dirty M.dim (Scratch M.block) r) (Dirty M.dim (Scratch M.block) r) ℂ),
      let V := swapJoint M.dim (Scratch M.block) r
      (M.before c).1.state.density = reduced (packed M.block (V * onSpare none σ * Vᴴ)) ∧
      dataMarginal σ = reduced (E.density (M.before c))

open RecorderFreshWorkspace in
theorem Wiring.toReadout {M : Machines} {E : Execution M} {W : ℕ} [NeZero W] (G : Wiring E W) : Readout E W where
  probe c hc := RecorderReadoutEncoding.probe_branch M.estimate G.fixedPlan G.fixedFine W G.dummy (M.alive c)
    G.rootCode G.outputCode (fineProbe (W := W) E.plan E.fine c) M.block M.label (E.density (M.before c))
    (G.live c hc) (G.common c hc) G.labels
  estimate := by
    intro c hc alive e
    obtain ⟨r,σ,physical,data⟩ := G.spare c hc alive
    rw [G.dataEstimate,physical,← data]
    exact estimate_after_swap M.block M.estimate (some e) σ

theorem Readout.fresh {M : Machines} {E : Execution M} {W : ℕ} [NeZero W] (D : Readout E W)
    (t : Fin M.T) : M.sourceRun.heavyMiss t = freshMissAt E.Q M.leaves M.decode
      (fineProbe (W := W) E.plan E.fine) t := by
  apply Eq.symm
  apply freshMissAt_recorded
  intro j x i hx
  exact recorded_terminal_event_joint M.block M.source M.estimate M.start (E.density (M.before (j,x)))
    _ M.label M.represent j x i M.gate M.layout (D.probe (j,x) hx) (D.estimate (j,x) hx)

/-- The local channel wiring and numerical repair and sampling budgets. -/
structure Budgets {M : Machines} (E : Execution M) (W : ℕ) [NeZero W] (s tol loss tau : ℝ) where
  wiring : Wiring E W
  grouped : RecorderRepairCost.PrefixBounds E.Q E.program E.candidates' W
  sourceCycle : ℝ
  sourceEstimate : ℝ
  completion : ℝ
  cycle_nonneg : 0 ≤ sourceCycle
  sourceStep : ∀ (j : ℕ) (hj : j+1 < M.T) (x : M.Tape),
    0 < M.source.kernel.logged.pathWeight (M.start,[]) x →
    let t : Fin M.T := ⟨j,by omega⟩
    let p := M.before (t,x)
    E.sourceScore p - SourceRepairCost.nextScore M.source.kernel.logged E.sourceScore p (x.1 t) ≤ sourceCycle
  stoppedEstimate : ∀ (t : Fin M.T) (x : M.Tape), 0 < M.source.kernel.logged.pathWeight (M.start,[]) x →
    let p := M.before (t,x)
    E.sourceScore p - SourceRepairCost.loggedStoppedEstimateScore M.source E.afterEstimate p ≤ sourceEstimate
  rootCompletion : ∀ (t : Fin M.T) (x : M.Tape), 0 < M.source.kernel.logged.pathWeight (M.start,[]) x →
    let p := M.before (t,x)
    SourceRepairCost.loggedStoppedEstimateScore M.source E.afterEstimate p -
      SourceRepairCost.completionScore E.plan E.program (t,x) (E.density p) ≤ completion
  scaledLoss : loss ≤ s * (E.sourceScore (M.start,[]) - RecorderRepairCost.liveStoppedScore E.Q E.program W)
  repairBudget : (((M.T-1 : ℕ) : ℝ) * sourceCycle + sourceEstimate + completion) +
    ((W-1 : ℕ) : ℝ) * RecorderRepairCost.weightedRate E.Q E.plan grouped.cycleRate +
    RecorderRepairCost.weightedRate E.Q E.plan grouped.finalRate ≤ tol
  sampleBudget : ((M.paddedPred+1 : ℕ) : ℝ) * M.sites / M.T ≤ tol / W
  pairBudget : (M.T : ℝ) * tau ≤ tol / W
  listBudget : 32 / (W : ℝ) ≤ tol

/-- The tree witnesses and cut consumed by the finite recorder accounting. -/
structure Bounds {M : Machines} (E : Execution M) (W : ℕ) [NeZero W] (s tol loss tau : ℝ)
    extends Budgets E W s tol loss tau where
  rootCount : InternalCandidateCount.TreeRootMixture E.rootWeight E.rootList
  arity : ℕ
  width : ℕ
  density : ℝ
  slack : ℕ
  density_nonneg : 0 ≤ density
  cut : SecondPhaseRawCut.StoppedCut arity width density slack (E.weight (W := W))
    rootTrial E.tree (rootHeavy M.leaves M.decode)
  opening : ∀ (z : M.Path W) (j : Fin W) (a : Fin M.labels),
    let c := z.1.2.1
    let pre := atPrefixRecord W j z.1.2.2.2
    0 < (((E.plan c).lookaheadFine W (E.fine c)).branch
      ⟨z.1.2.2.1,j,pre.1,pre.2.1,z.2 j⟩ (E.Q.block z.1.1 c)).trace.re →
    M.forget (z.2 j) = some a → ∃ u : OpenedTree (Fin M.sites) (Fin M.labels),
      u.value = a ∧ u.shape = E.tree z ∧ u.valid ∧ u.marked (rootListed M.leaves M.decode z j) ∧
      ∀ b, u.allows b ↔ b ∈ E.listAt z
  cutBudget : SecondPhaseRawCut.rootRate arity width density slack ≤ tol / W

def Bounds.recording {M : Machines} {E : Execution M} {W : ℕ} [NeZero W] {s tol loss tau : ℝ}
    (B : Bounds E W s tol loss tau) (hs : 0 ≤ s) :
    RecordingBoundsAt W s tol (s * E.missing W) loss (M.source.pairProbability M.start M.T) tau where
  Path := M.Path W
  Label := Fin M.labels
  encode := M.wire
  weight := E.weight
  candidates := E.listAt
  trial := rootTrial
  weight_nonneg := E.weight_nonneg
  rootCount := {
    History := M.Label × Fin M.roots
    observe := fun z => (z.1.2.1,z.1.2.2.1)
    mass := E.rootWeight
    list := E.rootList
    reads := fun _ => rfl
    marginal := E.rootMarginal W
    tree := B.rootCount }
  missingMass := (congrArg (s * ·) (RecorderFirstOccurrence.missingMass_eq_decorated
    E.Q E.plan W E.fine M.forget)).le
  T := M.T
  leafSample := (M.paddedPred+1 : ℕ) * M.sites / (M.T : ℝ)
  finiteErr := SecondPhaseRawCut.rootRate B.arity B.width B.density B.slack
  repairCost := tol
  source := M.sourceRun
  openings := leafOpeningCover M.sourceRun E.Q E.plan E.fine M.forget E.refines M.leaves M.decode
    B.wiring.toReadout.fresh E.tree E.listAt B.cut B.density_nonneg le_rfl (by
      intro z hz j a ha
      obtain ⟨label,live⟩ := RecorderFirstOccurrence.decorated_terminal_support
        E.Q E.plan W E.fine M.forget E.refines z j hz
      exact B.opening z j a live (label.trans ha))
  leafSampleBound := B.sampleBudget
  pairBudget := B.pairBudget
  finiteErrBound := B.cutBudget
  listBudget := B.listBudget
  repairBudget := le_rfl
  repair := RecorderRepairCost.toStepsOnPrefixes B.grouped E.fine M.forget hs
    (E.sourceScore (M.start,[])) _
    (SourceRepairCost.bound_recorded M.source M.start (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      E.sourceScore E.afterEstimate E.density E.positive E.plan E.program B.cycle_nonneg
      B.sourceStep B.stoppedEstimate B.rootCompletion) B.repairBudget B.scaledLoss

/-- Run the same compiler and inverter across public lengths. At each length
the compiler uses the scaled stopped-root miss and the extraction theorem
uses the success probability of the source pair sampler. -/
def AtLength {d M f gap H} (A : BindingAlgorithms (d := d) M f gap H)
    (k C n : ℕ) : Prop :=
  letI : NeZero (A.trials n) := ⟨(A.trials_pos n).ne'⟩
  let δ := inversePower n k / (A.grid n : ℝ)
  let tol := (C : ℝ) * (δ / (A.copies n : ℝ))^2 / (n+1 : ℕ)
  (∃ (K : Machines) (E : Execution K),
    Nonempty (Bounds E (A.trials n) (A.copies n) tol (A.loss n) (A.pairThreshold n)) ∧
    A.miss n = (A.copies n : ℝ) * E.missing (A.trials n) ∧
    A.pairSuccess n = (K.source.sampledPair K.start K.T true).toReal) ∧ A.tail n ≤ δ / 8

structure Reduction {d : ℕ → ℕ} (M : ComputationModel d) (f : FunctionFamily d)
    (gap : ℕ → ℝ) (H : TargetHashGame) (k : ℕ) where
  algorithms : BindingAlgorithms M f gap H
  run : ∃ C : ℕ, ∀ᶠ n in atTop, AtLength algorithms k C n

def Reduction.estimates {d M f gap H k} (D : Reduction (d := d) M f gap H k) :
    BindingEstimates M f gap H k where
  toBindingAlgorithms := D.algorithms
  recording := by
    obtain ⟨C, run⟩ := D.run
    refine ⟨C, run.mono ?_⟩
    intro n hn
    let _ : NeZero (D.algorithms.trials n) := ⟨(D.algorithms.trials_pos n).ne'⟩
    obtain ⟨⟨K,E,⟨B⟩,miss,pair⟩,tail⟩ := hn
    refine ⟨?_,tail⟩
    rw [miss,pair,← K.source.pairProbability_eq_sampled]
    exact ⟨.single (B.recording (Nat.cast_nonneg _))⟩

open TreeArgument TwoPhaseCommitment

structure Construction {d} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (T : TwoPhaseCommitment.Schedule) (F : NativeTargetHash.Family)
    extends TreeParameters M B f T F where
  recorders : ∀ (A : B.execution.Attack) (sign : Bool) (k : ℕ), Nonempty
    (Reduction M f (fun n => let t := B.execution.openingTest (protocol T) A n
      orient sign (t.shareGapSum (protocol T) n (T.copies.honestOpening.shareLabels t n))) F.targetHashGame k)

def Construction.tree {d M B f T F} (C : Construction (d := d) M B f T F) :
    TreeHypotheses M B f T F where
  toTreeParameters := C.toTreeParameters
  reductions A sign k := (C.recorders A sign k).map Reduction.estimates

theorem commitment {d M B f T F} (hf : IsPostQuantumOWF (d := d) M f)
    (C : Construction M B f T F) :
    B.execution.uniformClassicalP (protocol T) ∧ PerfectlyCorrect (protocol T) ∧
    StatisticallyHiding B.execution (protocol T) ∧ CollapseBinding B.execution (protocol T) :=
  TreeArgument.commitment hf C.tree

theorem mainClaim {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ T F, Nonempty (Construction M B f T F)) : MainClaim M B.execution := by
  apply TreeArgument.mainClaim M B
  intro f hcomp hlen
  obtain ⟨T,F,h⟩ := build f hcomp hlen
  exact ⟨T,F,h.map Construction.tree⟩

theorem argument {K R} (D : WitnessPreservingReduction K R) {d M B f T F}
    (hf : IsPostQuantumOWF (d := d) M f) (C : Construction M B f T F)
    (U : ProverInstruments.Family R) (L : CircuitSoundness.Compilation D U B.execution (protocol T))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (protocol T))
    {H : HonestClocks} (honest : HonestAccounting D (protocol T) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol T) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  TreeArgument.argument D hf C.tree U L N backend honest

end
end OwfCommit.RecorderArgument
