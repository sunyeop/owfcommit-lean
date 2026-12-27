import OwfCommit.Binding.NativeHybrid
import OwfCommit.Extraction.NativeExtraction
import OwfCommit.Extraction.NativeTrialCoupling

/-! Join the target attack, source inverter and recording bounds at one
security length before applying the asymptotic OWF reduction. -/
namespace OwfCommit.NativeSecurity
open Filter RecorderArgument TwoPhaseCommitment TreeArgument
open ArgumentReduction ArgumentTheorem VerifiedSimulation
open scoped Classical ENNReal
noncomputable section

/-- The reductions are single programs across all security lengths. The
two success probabilities are computed from the very same recorder. -/
structure Schedule {d} (M : ComputationModel d) (H : TargetHashGame) where
  adversary : H.Attack
  inverter : M.UniformQPT
  floorPower : ℕ
  gridPred : ℕ → ℕ
  copiesPred : ℕ → ℕ
  trialsPred : ℕ → ℕ
  loss : ℕ → ℝ
  threshold : ℕ → ℝ
  tail : ℕ → ℝ
  machine : ℕ → Machines
  execution : (n : ℕ) → Execution (machine n)
  polynomial : ∃ l : ℕ, ∀ᶠ n in atTop,
    (gridPred n+1)^2 * (copiesPred n+1) * (trialsPred n+1) ≤ (n+1)^l

namespace Schedule
variable {d} {M : ComputationModel d} {H : TargetHashGame} (D : Schedule M H)
abbrev G (n : ℕ) := D.gridPred n+1
abbrev C (n : ℕ) := D.copiesPred n+1
abbrev W (n : ℕ) := D.trialsPred n+1
def miss (n : ℕ) := (D.C n : ℝ) * (D.execution n).missing (D.W n)
def pair (n : ℕ) :=
  let K := D.machine n
  (K.source.sampledPair K.start K.T true).toReal
def tolerance (k constant n : ℕ) :=
  (constant : ℝ) * (inversePower n k / (D.G n : ℝ) / (D.C n : ℝ))^2 / (n+1 : ℕ)
end Schedule

/-- All three reductions share one choice of machines at every length.
The tree code is the one installed at the selected variant and copy in
the actual two-phase protocol. -/
structure At {d} {M : ComputationModel d} {H : TargetHashGame} (D : Schedule M H)
    (f : FunctionFamily d) (T : TwoPhaseCommitment.Schedule) (gap : ℕ → ℝ) (k constant n : ℕ) where
  finiteKeys : Fintype (H.Key n)
  copy : Fin (D.machine n).roots → Fin (T.componentsPred n+1) × Fin (T.repetitionsPred n+1)
  index : Fin (D.machine n).sites → Fin (D.machine n).labels → ℕ
  image : Fin (D.machine n).sites → Message → (D.machine n).Image
  rootIndex : Bits (T.inputPred n+1) ≃ Fin (2^(T.inputPred n+1))
  trees : NativeRecordingTree.Realization (NativeRecordingTree.Family.ofSchedule T n copy index image rootIndex)
    (D.execution n) (D.W n) (D.C n) (D.tolerance k constant n) (D.loss n) (D.threshold n)
  source : Source (D.machine n) (f n) (M.run D.inverter n) (D.threshold n) (inversePower n D.floorPower)
  program : CompilerTarget.Program (H.hash n) (D.C n) (D.W n)
  stages : CompilerTarget.Stages H D.adversary n (D.C n) (D.W n) program
  tests : letI := finiteKeys
          CompilerTarget.HybridTests (G := D.G n) program (gap n) (D.loss n) (D.tail n)
  trial : letI := finiteKeys
          NativeTrialCoupling.Realization program (H.keygen n) trees.terminal
  tailBudget : D.tail n ≤ (inversePower n k / (D.G n : ℝ))/8

structure Reduction {d} (M : ComputationModel d) (H : TargetHashGame) (f : FunctionFamily d)
    (T : TwoPhaseCommitment.Schedule) (gap : ℕ → ℝ) (k : ℕ) where
  schedule : Schedule M H
  constant : ℕ
  run : ∀ᶠ n in atTop, Nonempty (At schedule f T gap k constant n)

namespace Reduction
variable {d} {M : ComputationModel d} {H : TargetHashGame} {f : FunctionFamily d}
  {T : TwoPhaseCommitment.Schedule} {gap : ℕ → ℝ} {k : ℕ} (R : Reduction M H f T gap k)

def estimates : BindingEstimates M f gap H k where
  adversary := R.schedule.adversary
  grid := R.schedule.G
  copies := R.schedule.C
  trials := R.schedule.W
  miss := R.schedule.miss
  loss := R.schedule.loss
  tail := R.schedule.tail
  pairSuccess := R.schedule.pair
  pairThreshold := R.schedule.threshold
  grid_pos _ := Nat.zero_lt_succ _
  copies_pos _ := Nat.zero_lt_succ _
  trials_pos _ := Nat.zero_lt_succ _
  polynomial := R.schedule.polynomial
  compiler := by
    filter_upwards [R.run] with n hn
    obtain ⟨Q⟩ := hn
    let _ := Q.finiteKeys
    exact ⟨CompilerTarget.hybridCompiler Q.stages Q.tests.hybrid Q.trial.coupling⟩
  extractPair := by
    refine ⟨R.schedule.inverter,R.schedule.floorPower,R.run.mono ?_⟩
    rintro n ⟨Q⟩
    exact ⟨Q.source.extraction⟩
  recording := by
    refine ⟨R.constant,R.run.mono ?_⟩
    rintro n ⟨Q⟩
    refine ⟨?_,Q.tailBudget⟩
    have recorded := Q.trees.bounds.recording (Nat.cast_nonneg _)
    rw [(R.schedule.machine n).source.pairProbability_eq_sampled] at recorded
    exact ⟨.single recorded⟩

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
end OwfCommit.NativeSecurity
