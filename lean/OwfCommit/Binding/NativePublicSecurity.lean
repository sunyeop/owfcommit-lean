import OwfCommit.Extraction.NativeIHMixedReplay
import OwfCommit.Binding.NativeTerminalTrial
import OwfCommit.Extraction.NativeExtraction
import OwfCommit.Binding.NativeHybrid

/-! The compiler and source extractor use one public context law. Each
context has its own initialized recorder and local wire interpretation.
The two reductions still use a single uniform attacker and inverter. -/
namespace OwfCommit.NativePublicSecurity

open Filter RecorderArgument TwoPhaseCommitment TreeArgument NativeSecurity
open ArgumentReduction ArgumentTheorem VerifiedSimulation
open SourceStopExecution.Recorder SourceRootReadout RecorderInstrument
open scoped Classical ENNReal
noncomputable section

/-- Keep the dimensions and serialized root protocol fixed while installing
the source operations and private layout of one public context. -/
structure Variation (K : Machines) where
  source : Operations K.sites (K.paddedPred+1) (Padded K.block) K.estimates
    (K.seedsPred+1) K.indices K.fingerprints K.Image
  start : Memory (Padded K.block)
  gate : source.lookahead = paddedGate K.block
  represent : Fin K.outputs → Option (Fin (Padded K.block))
  layout : RecordLayout K.block source represent

def Variation.machine {K : Machines} (V : Variation K) : Machines :=
  { K with
    source := V.source
    start := V.start
    gate := V.gate
    represent := V.represent
    layout := V.layout }

def Variation.family {Θ : Type} {K : Machines} (V : Θ → Variation K) :
    NativeIHMixedReplay.Family Θ K.Image K.sites (K.paddedPred+1) (Padded K.block)
      K.estimates (K.seedsPred+1) K.indices K.fingerprints where
  operations θ := (V θ).machine.source
  start θ := (V θ).machine.start

/-- The algorithms and polynomial schedules are uniform. The per-length
proof data may use a finite family of public contexts. -/
structure Schedule {d} (M : ComputationModel d) (H : TargetHashGame) where
  adversary : H.Attack
  inverter : M.UniformQPT
  floorPower : ℕ
  gridPred : ℕ → ℕ
  copiesPred : ℕ → ℕ
  trialsPred : ℕ → ℕ
  threshold : ℕ → ℝ
  tail : ℕ → ℝ
  machine : ℕ → Machines
  polynomial : ∃ l : ℕ, ∀ᶠ n in atTop,
    (gridPred n+1)^2 * (copiesPred n+1) * (trialsPred n+1) ≤ (n+1)^l

namespace Schedule
variable {d} {M : ComputationModel d} {H : TargetHashGame} (D : Schedule M H)
abbrev G (n : ℕ) := D.gridPred n+1
abbrev C (n : ℕ) := D.copiesPred n+1
abbrev W (n : ℕ) := D.trialsPred n+1
def tolerance (k constant n : ℕ) : ℝ :=
  (constant : ℝ) * (inversePower n k / (D.G n : ℝ) / (D.C n : ℝ))^2 / (n+1 : ℕ)
end Schedule

/-- At one length, the same local executions supply both the recording
budget and the compiler's retained reflected branches. -/
structure PublicRound {d} {M : ComputationModel d} {H : TargetHashGame} (D : Schedule M H)
    (f : FunctionFamily d) (T : TwoPhaseCommitment.Schedule) (gap : ℕ → ℝ) (k constant n : ℕ) where
  finiteKeys : Fintype (H.Key n)
  source : SourceData (D.machine n) (f n) (M.run D.inverter n) (D.threshold n) (inversePower n D.floorPower)
  variation : Fin source.readout.schedule.contexts → Variation (D.machine n)
  execution : ∀ θ, Execution (variation θ).machine
  copy : Fin source.readout.schedule.contexts → Fin (D.machine n).roots →
    Fin (T.componentsPred n+1) × Fin (T.repetitionsPred n+1)
  index : Fin source.readout.schedule.contexts → Fin (D.machine n).sites → Fin (D.machine n).labels → ℕ
  image : Fin source.readout.schedule.contexts → Fin (D.machine n).sites → Message → (D.machine n).Image
  rootIndex : Bits (T.inputPred n+1) ≃ Fin (2^(T.inputPred n+1))
  lossAt : Fin source.readout.schedule.contexts → ℝ
  trees : ∀ θ, NativeRecordingTree.Realization
    (NativeRecordingTree.Family.ofSchedule (M := (variation θ).machine) T n
      (copy θ) (index θ) (image θ) rootIndex)
    (execution θ) (D.W n) (D.C n) (D.tolerance k constant n) (lossAt θ) (D.threshold n)
  alignment : NativeIHMixedReplay.Alignment source.ih (Variation.family variation) source.readout.schedule.contextLaw
  program : CompilerTarget.Program (H.hash n) (D.C n) (D.W n)
  stages : CompilerTarget.Stages H D.adversary n (D.C n) (D.W n) program
  tests : letI := finiteKeys
          CompilerTarget.HybridTests (G := D.G n) program (gap n)
            (recordingAverage source.readout.schedule.contextLaw lossAt) (D.tail n)
  trials : letI := finiteKeys
           NativeTerminalTrial.Evidence program source.readout.schedule.contextLaw (H.keygen n)
             (fun θ => (trees θ).terminal)
  tailBudget : D.tail n ≤ (inversePower n k / (D.G n : ℝ))/8

namespace PublicRound

variable {d} {M : ComputationModel d} {H : TargetHashGame} {D : Schedule M H}
  {f : FunctionFamily d} {T : TwoPhaseCommitment.Schedule} {gap : ℕ → ℝ} {k constant n : ℕ}
  (Q : PublicRound D f T gap k constant n)

abbrev context := Q.source.readout.schedule.contextLaw

def miss : ℝ := NativePublicCompiler.mixedMissing Q.context Q.execution (D.C n) (D.W n)

def loss : ℝ := recordingAverage Q.context Q.lossAt

def pair : ℝ := recordingAverage Q.context ((Variation.family Q.variation).pairAt (T := (D.machine n).T))

def compiler : CompilerBoundsAt (D.G n) (D.C n) (D.W n) (gap n)
    ((H.experiment D.adversary n) true).toReal Q.miss Q.loss (D.tail n) := by
  letI := Q.finiteKeys
  exact CompilerTarget.hybridBounds Q.stages Q.tests.hybrid Q.trials.bound

def extract : SourceExtractionAt (f n) (M.run D.inverter n) Q.pair (D.threshold n)
    (inversePower n D.floorPower) :=
  Q.source.ofPairMass Q.alignment.pairMass

private def recording_cast {W : ℕ} {s tol miss loss p q tau : ℝ} (h : p = q)
    (B : RecordingBoundsAt W s tol miss loss p tau) : RecordingBoundsAt W s tol miss loss q tau :=
  h ▸ B

private theorem recording_length_cast {W : ℕ} {s tol miss loss p q tau : ℝ} (h : p = q)
    (B : RecordingBoundsAt W s tol miss loss p tau) :
    (recording_cast h B).T = B.T := by
  cases h
  rfl

set_option maxHeartbeats 1000000 in
def recording : RecordingCertificate (D.W n) (D.C n) (D.tolerance k constant n)
    Q.miss Q.loss Q.pair (D.threshold n) := by
  let missAt θ : ℝ := (D.C n : ℝ) * (Q.execution θ).missing (D.W n)
  let component θ := (Q.trees θ).bounds.recording (Nat.cast_nonneg (D.C n))
  have hpair (θ : Fin Q.source.readout.schedule.contexts) :
      (Q.variation θ).machine.source.pairProbability (Q.variation θ).machine.start (D.machine n).T =
        (Variation.family Q.variation).pairAt (T := (D.machine n).T) θ :=
    (Q.variation θ).machine.source.pairProbability_eq_sampled (Q.variation θ).machine.start (D.machine n).T
  let measured (θ : Fin Q.source.readout.schedule.contexts) : RecordingBoundsAt (D.W n) (D.C n)
      (D.tolerance k constant n) (missAt θ) (Q.lossAt θ)
      ((Variation.family Q.variation).pairAt (T := (D.machine n).T) θ) (D.threshold n) :=
    recording_cast (hpair θ) (component θ)
  have length (θ : Fin Q.source.readout.schedule.contexts) : (measured θ).T = (D.machine n).T := by
    exact recording_length_cast (hpair θ) (component θ)
  have pairMass : Q.source.ih.pairMass Q.context = Q.pair := Q.alignment.pairMass
  rw [← pairMass]
  exact Q.alignment.certificate missAt Q.lossAt measured length le_rfl le_rfl

theorem estimatesAt :
    Nonempty (CompilerBoundsAt (D.G n) (D.C n) (D.W n) (gap n)
      ((H.experiment D.adversary n) true).toReal Q.miss Q.loss (D.tail n)) ∧
    Nonempty (SourceExtractionAt (f n) (M.run D.inverter n) Q.pair (D.threshold n)
      (inversePower n D.floorPower)) ∧
    Nonempty (RecordingCertificate (D.W n) (D.C n) (D.tolerance k constant n)
      Q.miss Q.loss Q.pair (D.threshold n)) :=
  ⟨⟨Q.compiler⟩, ⟨Q.extract⟩, ⟨Q.recording⟩⟩

end PublicRound

structure Reduction {d} (M : ComputationModel d) (H : TargetHashGame) (f : FunctionFamily d)
    (T : TwoPhaseCommitment.Schedule) (gap : ℕ → ℝ) (k : ℕ) where
  schedule : Schedule M H
  constant : ℕ
  run : ∀ᶠ n in atTop, Nonempty (PublicRound schedule f T gap k constant n)

namespace Reduction

variable {d} {M : ComputationModel d} {H : TargetHashGame} {f : FunctionFamily d}
  {T : TwoPhaseCommitment.Schedule} {gap : ℕ → ℝ} {k : ℕ} (R : Reduction M H f T gap k)

/-- All three proof-only success functions use the same selected round.
The algorithms remain the uniform programs stored in `schedule`. -/
def selected (n : ℕ) : Option (PublicRound R.schedule f T gap k R.constant n) :=
  if h : Nonempty (PublicRound R.schedule f T gap k R.constant n) then some (Classical.choice h) else none

theorem eventually_selected : ∀ᶠ n in atTop, ∃ Q, R.selected n = some Q := by
  filter_upwards [R.run] with n h
  exact ⟨Classical.choice h, dite_eq_left h⟩

def estimates : BindingEstimates M f gap H k where
  adversary := R.schedule.adversary
  grid := R.schedule.G
  copies := R.schedule.C
  trials := R.schedule.W
  miss n := ((R.selected n).map PublicRound.miss).getD 0
  loss n := ((R.selected n).map PublicRound.loss).getD 0
  tail := R.schedule.tail
  pairSuccess n := ((R.selected n).map PublicRound.pair).getD 0
  pairThreshold := R.schedule.threshold
  grid_pos _ := Nat.zero_lt_succ _
  copies_pos _ := Nat.zero_lt_succ _
  trials_pos _ := Nat.zero_lt_succ _
  polynomial := R.schedule.polynomial
  compiler := by
    filter_upwards [R.eventually_selected] with n h
    obtain ⟨Q,choice⟩ := h
    rw [choice]
    exact ⟨Q.compiler⟩
  extractPair := by
    refine ⟨R.schedule.inverter,R.schedule.floorPower,R.eventually_selected.mono ?_⟩
    rintro n ⟨Q,choice⟩
    rw [choice]
    exact ⟨Q.extract⟩
  recording := by
    refine ⟨R.constant,R.eventually_selected.mono ?_⟩
    rintro n ⟨Q,choice⟩
    rw [choice]
    exact ⟨⟨Q.recording⟩,Q.tailBudget⟩

end Reduction

structure Construction {d} (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d)
    (T : TwoPhaseCommitment.Schedule) (F : NativeTargetHash.Family) extends TreeParameters M B f T F where
  bind : ∀ (A : B.execution.Attack) (sign : Bool) (k : ℕ), Nonempty
    (Reduction M F.targetHashGame f T (fun n => let t := B.execution.openingTest (protocol T) A n
      orient sign (t.shareGapSum (protocol T) n (T.copies.honestOpening.shareLabels t n))) k)

def Construction.tree {d M B f T F} (D : Construction (d := d) M B f T F) : TreeHypotheses M B f T F where
  toTreeParameters := D.toTreeParameters
  reductions A sign k := (D.bind A sign k).map Reduction.estimates

theorem commitment {d M B f T F} (hf : IsPostQuantumOWF (d := d) M f)
    (D : Construction M B f T F) :
    B.execution.uniformClassicalP (protocol T) ∧ PerfectlyCorrect (protocol T) ∧
      StatisticallyHiding B.execution (protocol T) ∧ CollapseBinding B.execution (protocol T) :=
  TreeArgument.commitment hf D.tree

theorem commitment_of_construction {d} (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ T F, Nonempty (Construction M B f T F)) : MainClaim M B.execution := by
  apply TreeArgument.commitment_of_construction M B
  intro f p len
  obtain ⟨T,F,C⟩ := build f p len
  exact ⟨T,F,C.map Construction.tree⟩

theorem argument {K R} (D : WitnessPreservingReduction K R) {d M B f T F}
    (hf : IsPostQuantumOWF (d := d) M f) (C : Construction M B f T F)
    (U : ProverInstruments.Family R) (L : CircuitSoundness.Compilation D U B.execution (protocol T))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (protocol T))
    {H : HonestClocks} (honest : HonestAccounting D (protocol T) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol T) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  TreeArgument.argument D hf C.tree U L N backend honest

end
end OwfCommit.NativePublicSecurity
