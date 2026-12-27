import OwfCommit.Trees.ProtocolGrid
import OwfCommit.Trees.NativePhaseHiding

/-!
# Security of the fixed commitment schedule

The source bucket, amplified overlap and integer root threshold select the index used in
the analysis. The protocol executes the full public schedule and is perfectly correct
even at the exceptional lengths.
-/
namespace OwfCommit.ScheduledSecurity
open Filter TreeArgument TwoPhaseCommitment NativePhaseHiding
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

/-- Every honestly generated opening of the scheduled protocol is accepted,
including at the exceptional lengths, independently of the security proof. -/
theorem perfectlyCorrect (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) :
    PerfectlyCorrect (protocol (ProtocolGrid.schedule K f)) :=
  (ProtocolGrid.schedule K f).copies.perfectlyCorrect

/-- Find the grid component whose public parameters match the thresholds selected in the
analysis. -/
def selectedIndex (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
    (normal : ThresholdParameters.output n 0 < n) (A : TreeThresholds (f n) (ThresholdParameters.depth n)) :
    Fin ((ProtocolGrid.schedule K f).componentsPred n+1) :=
  (ProtocolGrid.thresholdAt K f n normal).symm (ThresholdParameters.selected A _)

/-- The two local replay proofs concern one identified public variant.
The tree code at this variant is identical at all repetitions. -/
structure Replay (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (normal : ThresholdParameters.output n 0 < n) (A : TreeThresholds (f n) (ThresholdParameters.depth n)) : Prop where
  first : ∀ {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages),
    Nonempty (FirstEvidence ((ProtocolGrid.schedule K f).tree n (selectedIndex K f normal A) 0) Q)
  second : ∀ {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages),
    Nonempty (SecondEvidence ((ProtocolGrid.schedule K f).setup n)
      ((ProtocolGrid.schedule K f).tree n (selectedIndex K f normal A) 0) Q)

/-- Efficient execution and the target-hash reduction are common to the whole schedule.
Replay is required at each selected index for sufficiently large lengths. The binding
reduction is indexed by a sender, sign and exponent. -/
structure Security (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d)
    (K : ProtocolGrid.KeyWire F) where
  efficient : B.execution.uniformClassicalP (protocol (ProtocolGrid.schedule K f))
  targetReduction : NativeTargetHash.ClassicalTargetReduction F M f
  replay : ∀ᶠ n in atTop, ∀ (h : ThresholdParameters.output n 0 < n)
    (A : TreeThresholds (f n) (ThresholdParameters.depth n)), Replay K f n h A
  bind : ∀ (attack : B.execution.Attack) (sign : Bool) (k : ℕ),
    let T := ProtocolGrid.schedule K f
    Nonempty (NativePublicSecurity.Reduction M F.targetHashGame f T (fun n =>
      let test := B.execution.openingTest (protocol T) attack n
      orient sign (test.shareGapSum (protocol T) n (T.copies.honestOpening.shareLabels test n))) k)

/-- Use the same selected index for every repetition and instantiate the two-phase hiding
argument with the grid's public widths and mask. -/
def Security.construction {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : ProtocolGrid.KeyWire F} (S : Security M B f K) :
    NativePhaseHiding.Construction M B f (ProtocolGrid.schedule K f) F where
  efficient := S.efficient
  depth := ThresholdParameters.depth
  normal := ThresholdParameters.eventual_normal.mono fun _ hn => decide_eq_true hn
  repetitions := Eventually.of_forall (ProtocolGrid.repetitionCount K f)
  maskInputWidth := ProtocolGrid.inputWidth K f
  maskOutputWidth n _ := ProtocolGrid.outputWidth K f n
  maskUniversal n _ := ProtocolGrid.maskUniversal K f n
  baseReduction := S.targetReduction
  good := by
    filter_upwards [ThresholdParameters.eventual_normal,S.replay] with n normal replay
    intro A
    let E := replay normal A
    exact ⟨selectedIndex K f normal A,fun _ => ⟨ProtocolGrid.inputWidth K f n (by omega),E.first,E.second⟩⟩
  bind := S.bind

theorem commitment {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : ProtocolGrid.KeyWire F} (hf : IsPostQuantumOWF M f)
    (S : Security M B f K) :
    let P := protocol (ProtocolGrid.schedule K f)
    B.execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧ StatisticallyHiding B.execution P ∧
      CollapseBinding B.execution P :=
  NativePhaseHiding.commitment hf S.construction

theorem commitment_of_construction (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (K : ProtocolGrid.KeyWire F), Nonempty (Security M B f K)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,K,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨protocol (ProtocolGrid.schedule K f),commitment hf S⟩

theorem argument {L R} (D : WitnessPreservingReduction L R)
    {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : ProtocolGrid.KeyWire F} (hf : IsPostQuantumOWF M f) (S : Security M B f K)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (protocol (ProtocolGrid.schedule K f)))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (protocol (ProtocolGrid.schedule K f)))
    {H : HonestClocks} (honest : HonestAccounting D (protocol (ProtocolGrid.schedule K f)) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol (ProtocolGrid.schedule K f)) N
      backend.faithfulDilation (SourceSimulator.registerClock D backend.clock).time :=
  NativePhaseHiding.argument D hf S.construction U C N backend honest

end
end OwfCommit.ScheduledSecurity
