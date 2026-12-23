import V19Grid
import NativePhaseHiding

/-! Security of the fixed v19 schedule at the index selected by the source
bucket, the amplified overlap and the integer root threshold. -/
namespace OwfCommit.V19Theorem
open Filter TreeArgument TwoPhaseCommitment NativePhaseHiding
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

/-- Every honestly generated opening of the scheduled protocol is accepted,
including at the exceptional lengths, independently of the security proof. -/
theorem perfectlyCorrect (K : V19Grid.KeyWire F) (f : FunctionFamily d) :
    PerfectlyCorrect (protocol (V19Grid.schedule K f)) :=
  (V19Grid.schedule K f).copies.perfectlyCorrect

def selectedIndex (K : V19Grid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
    (normal : V19Parameters.output n 0 < n) (A : TreeThresholds (f n) (V19Parameters.depth n)) :
    Fin ((V19Grid.schedule K f).componentsPred n+1) :=
  (V19Grid.thresholdAt K f n normal).symm (V19Parameters.selected A _)

/-- The two local replay proofs concern one identified public variant.
The tree code at this variant is identical at all repetitions. -/
structure Replay (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (normal : V19Parameters.output n 0 < n) (A : TreeThresholds (f n) (V19Parameters.depth n)) : Prop where
  first : ∀ {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages),
    Nonempty (FirstEvidence ((V19Grid.schedule K f).tree n (selectedIndex K f normal A) 0) Q)
  second : ∀ {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages),
    Nonempty (SecondEvidence ((V19Grid.schedule K f).setup n)
      ((V19Grid.schedule K f).tree n (selectedIndex K f normal A) 0) Q)

structure Security (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d)
    (K : V19Grid.KeyWire F) where
  efficient : B.execution.uniformClassicalP (protocol (V19Grid.schedule K f))
  targetReduction : NativeTargetHash.ClassicalTargetReduction F M f
  replay : ∀ᶠ n in atTop, ∀ (h : V19Parameters.output n 0 < n)
    (A : TreeThresholds (f n) (V19Parameters.depth n)), Replay K f n h A
  bind : ∀ (attack : B.execution.Attack) (sign : Bool) (k : ℕ),
    let T := V19Grid.schedule K f
    Nonempty (NativePublicSecurity.Reduction M F.targetHashGame f T (fun n =>
      let test := B.execution.openingTest (protocol T) attack n
      orient sign (test.shareGapSum (protocol T) n (T.copies.honestOpening.shareLabels test n))) k)

def Security.construction {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : V19Grid.KeyWire F} (S : Security M B f K) :
    NativePhaseHiding.Construction M B f (V19Grid.schedule K f) F where
  efficient := S.efficient
  depth := V19Parameters.depth
  normal := V19Parameters.eventual_normal.mono fun _ hn => decide_eq_true hn
  repetitions := Eventually.of_forall (V19Grid.repetitionCount K f)
  maskInputWidth := V19Grid.inputWidth K f
  maskOutputWidth n _ := V19Grid.outputWidth K f n
  maskUniversal n _ := V19Grid.maskUniversal K f n
  baseReduction := S.targetReduction
  good := by
    filter_upwards [V19Parameters.eventual_normal,S.replay] with n normal replay
    intro A
    let E := replay normal A
    exact ⟨selectedIndex K f normal A,fun _ => ⟨V19Grid.inputWidth K f n (by omega),E.first,E.second⟩⟩
  bind := S.bind

theorem commitment {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : V19Grid.KeyWire F} (hf : IsPostQuantumOWF M f)
    (S : Security M B f K) :
    let P := protocol (V19Grid.schedule K f)
    B.execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧ StatisticallyHiding B.execution P ∧
      CollapseBinding B.execution P :=
  NativePhaseHiding.commitment hf S.construction

theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (K : V19Grid.KeyWire F), Nonempty (Security M B f K)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,K,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨protocol (V19Grid.schedule K f),commitment hf S⟩

theorem argument {L R} (D : WitnessPreservingReduction L R)
    {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : V19Grid.KeyWire F} (hf : IsPostQuantumOWF M f) (S : Security M B f K)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (protocol (V19Grid.schedule K f)))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (protocol (V19Grid.schedule K f)))
    {H : HonestClocks} (honest : HonestAccounting D (protocol (V19Grid.schedule K f)) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol (V19Grid.schedule K f)) N
      backend.faithfulDilation (SourceSimulator.registerClock D backend.clock).time :=
  NativePhaseHiding.argument D hf S.construction U C N backend honest

end
end OwfCommit.V19Theorem
