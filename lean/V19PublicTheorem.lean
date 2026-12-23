import V19StoppedSecurity
import V19Abort

/-! The two manuscript conclusions for the scheduled protocol with public
abort at the first malformed exchange. -/
namespace OwfCommit.V19PublicTheorem
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

abbrev protocol (K : V19Grid.KeyWire F) (f : FunctionFamily d) :=
  (V19Abort.rule K f).protocol (V19StoppedSecurity.padded K f)

theorem empty_challenge_rejected (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (later : Transcript) (b : Bool) (w : Message) :
    (protocol K f).verify n (([],[]) :: later) b w = false := by
  change ((V19Abort.rule K f).valid n (([],[]) :: later) && _) = false
  rw [V19Abort.reject_initial_empty K f n later,Bool.false_and]

theorem perfectlyCorrect (K : V19Grid.KeyWire F) (f : FunctionFamily d) :
    PerfectlyCorrect (protocol K f) :=
  (V19Abort.rule K f).perfectlyCorrect _ (V19Theorem.perfectlyCorrect K f) (V19Abort.honestValid K f)

abbrev Security (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d) (K : V19Grid.KeyWire F) :=
  V19StoppedSecurity.Security M B f K (V19Abort.rule K f)

theorem commitment {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : V19Grid.KeyWire F} (hf : IsPostQuantumOWF M f) (S : Security M B f K) :
    B.uniformClassicalP (protocol K f) ∧ PerfectlyCorrect (protocol K f) ∧
      StatisticallyHiding B.execution (protocol K f) ∧ CollapseBinding B.execution (protocol K f) :=
  V19StoppedSecurity.commitment hf S (V19Abort.honestValid K f)

theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (K : V19Grid.KeyWire F), Nonempty (Security M B f K)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,K,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨protocol K f,commitment hf S⟩

theorem argument {L R} (D : WitnessPreservingReduction L R)
    {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : V19Grid.KeyWire F} (hf : IsPostQuantumOWF M f) (S : Security M B f K)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (protocol K f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (protocol K f))
    {H : HonestClocks} (honest : HonestAccounting D (protocol K f) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol K f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time := by
  obtain ⟨efficient,correct,hide,bind⟩ := commitment hf S
  exact CertifiedArgument.argument_of_commitment D _ U C N backend honest
    (SourceSimulator.registerClock D backend.clock) efficient correct hide bind

end
end OwfCommit.V19PublicTheorem
