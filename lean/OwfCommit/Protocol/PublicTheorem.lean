import OwfCommit.Binding.Reduction.StoppedSecurity
import OwfCommit.Trees.ExchangeGrammar

/-!
# Bit commitment with public rejection of malformed exchanges

The protocol applies the stopping rule to the padded schedule. Every honest transcript
passes that rule, while a failed initial exchange leads to rejection for every
continuation.
-/
namespace OwfCommit.PublicTheorem
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

/-- The scheduled protocol with the public validity check incorporated into verification. -/
abbrev protocol (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) :=
  (ExchangeGrammar.rule K f).protocol (StoppedSecurity.padded K f)

/-- An empty first message paired with an empty reply causes rejection for every suffix,
claimed bit and witness. -/
theorem empty_challenge_rejected (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (later : Transcript) (b : Bool) (w : Message) :
    (protocol K f).verify n (([],[]) :: later) b w = false := by
  change ((ExchangeGrammar.rule K f).valid n (([],[]) :: later) && _) = false
  rw [ExchangeGrammar.reject_initial_empty K f n later,Bool.false_and]

/-- The public check accepts the honest transcript on all tapes and at every length. -/
theorem perfectlyCorrect (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) :
    PerfectlyCorrect (protocol K f) :=
  (ExchangeGrammar.rule K f).perfectlyCorrect _ (ScheduledSecurity.perfectlyCorrect K f) (ExchangeGrammar.honestValid K f)

/-- The construction and security data for the schedule with this specific stopping rule. -/
abbrev Security (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d) (K : ProtocolGrid.KeyWire F) :=
  StoppedSecurity.Security M B f K (ExchangeGrammar.rule K f)

/-- Combine the public stopping rule and security data with one-wayness to obtain
correctness, hiding, collapse-binding and honest efficiency. -/
theorem commitment {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : ProtocolGrid.KeyWire F} (hf : IsPostQuantumOWF M f) (S : Security M B f K) :
    B.uniformClassicalP (protocol K f) ∧ PerfectlyCorrect (protocol K f) ∧
      StatisticallyHiding B.execution (protocol K f) ∧ CollapseBinding B.execution (protocol K f) :=
  StoppedSecurity.commitment hf S (ExchangeGrammar.honestValid K f)

theorem commitment_of_construction (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (K : ProtocolGrid.KeyWire F), Nonempty (Security M B f K)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,K,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨protocol K f,commitment hf S⟩

/-- Apply the graph security reductions and simulator with the same publicly checked bit
protocol at every edge. -/
theorem argument {L R} (D : WitnessPreservingReduction L R)
    {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : ProtocolGrid.KeyWire F} (hf : IsPostQuantumOWF M f) (S : Security M B f K)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (protocol K f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (protocol K f))
    {H : HonestClocks} (honest : HonestAccounting D (protocol K f) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol K f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time := by
  obtain ⟨efficient,correct,hide,bind⟩ := commitment hf S
  exact CertifiedArgument.argument_of_commitment D _ U C N backend honest
    (SourceSimulator.registerClock D backend.clock) efficient correct hide bind

end
end OwfCommit.PublicTheorem
