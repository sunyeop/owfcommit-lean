import OwfCommit.Arguments.OperationalArgument
import OwfCommit.Arguments.Soundness.CircuitSoundness
import OwfCommit.Binding.GuessCircuitCost
import OwfCommit.Simulation.SourceSimulator
import OwfCommit.Simulation.SampledHonest

/-!
# Argument security with explicit running times

Combine the commitment guarantees with a witness-preserving reduction, a soundness compiler
and a verifier simulator. The argument theorem includes polynomial running times for the
honest parties and the compiled simulator.
-/
namespace OwfCommit.CertifiedArgument

open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
noncomputable section

/-- The source verifier and its simulator run the sampled graph protocol through
    the same public statement encoding and final readout. -/
abbrev views {K R} (D : WitnessPreservingReduction K R) (N : NativePrograms)
    (F : N.FaithfulDilation) : RelationViewModel :=
  CompiledViews.model D (SampledHonest.programsWith N F).schedule.model

/-- The compiler is fixed before the simulator's statistical and running-time
    guarantees. Its input names the verifier; its operations are those of the
    simulator in the scheduled view model. -/
structure Conclusion {K R} (D : WitnessPreservingReduction K R) (U : ProverInstruments.Family R)
    (E : ExecutionModel) (H : HonestClocks) (P : BitProtocol) (N : NativePrograms)
    (F : N.FaithfulDilation) (time : N.Verifier → ℕ → Message → ℕ → ℕ) : Prop where
  efficient : E.uniformClassicalP P
  honestTime : H.Polynomial P
  wireComplete : WireComplete D P
  security : ArgumentSecurity D (U.machines.falseRuns WireSoundness.verifier) (views D N F) P
  compiledViews : SourceSimulator.SecureWith (R := R) (views D N F) P
    (SampledHonest.programsWith N F).compile
  simulatorTime : SourceSimulator.Polynomial (SampledHonest.programsWith N F).compile time

/-- Start with the particular commitment, local prover and verifier operations,
    and a witness-preserving graph reduction. The same compiled simulator handles
    all true witnesses and entangled references and has a polynomial source clock. -/
theorem argument_of_commitment {K R} (D : WitnessPreservingReduction K R)
    {B : SenderSemantics} (P : BitProtocol) (U : ProverInstruments.Family R)
    (L : CircuitSoundness.Compilation D U B.execution P) (N : NativePrograms)
    {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G P)
    {H : HonestClocks} (honest : HonestAccounting D P H)
    (source : SourceSimulator.WrapperClock D backend.clock)
    (efficient : B.execution.uniformClassicalP P) (correct : PerfectlyCorrect P)
    (hide : StatisticallyHiding B.execution P) (bind : CollapseBinding B.execution P) :
    Conclusion D U B.execution H P N backend.faithfulDilation source.time := by
  let F := backend.faithfulDilation
  let programs := SampledHonest.programsWith N F
  have secure : SourceSimulator.SecureWith (R := R) (views D N F) P programs.compile :=
    SourceSimulator.of_graph D (V := programs.schedule.model) programs.compile
      (SampledHonest.compiled_secure N F hide)
  exact {
    efficient := efficient
    honestTime := honest.polynomial
    wireComplete := complete_on_wire D P correct
    security := {
      complete := fun n _ _ hw => D.repeated_perfectCompleteness P correct n hw
      sound := L.sound correct bind
      zeroKnowledge := fun A => ⟨programs.compile A, secure A⟩ }
    compiledViews := secure
    simulatorTime := source.polynomial backend.polynomial }

/-- Conditional form of the manuscript theorem for a specified uniform execution
    model. The protocol-specific tree construction and the local gate realizations
    appear in the hypotheses rather than as global axioms. -/
theorem argument {K R} (D : WitnessPreservingReduction K R) {d : ℕ → ℕ}
    {M : ComputationModel d} {f : FunctionFamily d} {B : SenderSemantics}
    {P : BitProtocol} {family : NativeTargetHash.Family}
    (hf : IsPostQuantumOWF M f) (C : NativeConstruction M B f P family)
    (U : ProverInstruments.Family R) (L : CircuitSoundness.Compilation D U B.execution P)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G P)
    {H : HonestClocks} (honest : HonestAccounting D P H)
    (source : SourceSimulator.WrapperClock D backend.clock := SourceSimulator.registerClock D backend.clock) :
    Conclusion D U B.execution H P N backend.faithfulDilation source.time := by
  obtain ⟨efficient, correct, hide, bind⟩ := C.security hf
  exact argument_of_commitment D P U L N backend honest source efficient correct hide bind

/-- Existence form for a family of OWFs in a fixed machine model. The tree
    construction and the implementations are supplied before security of
    the chosen OWF is used. -/
theorem exists_argument {K R} (D : WitnessPreservingReduction K R) {d : ℕ → ℕ}
    (M : ComputationModel d) (B : SenderSemantics) (U : ProverInstruments.Family R)
    (N : NativePrograms) (G : SimulatorCost.GateSet) (H : HonestClocks)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c * (n+1)^k) →
      ∃ P F, Nonempty (NativeConstruction M B f P F))
    (implement : ∀ {f P F}, NativeConstruction M B f P F →
      Nonempty (CircuitSoundness.Compilation D U B.execution P) ∧
      Nonempty (GuessCircuitCost.Backend N G P) ∧ Nonempty (HonestAccounting D P H)) :
    ∀ f : FunctionFamily d, IsPostQuantumOWF M f → ∃ (P : BitProtocol)
      (backend : GuessCircuitCost.Backend N G P),
      Conclusion D U B.execution H P N backend.faithfulDilation
        (SourceSimulator.registerClock D backend.clock).time := by
  intro f hf
  obtain ⟨P,F,⟨C⟩⟩ := build f hf.computable hf.outputLength
  obtain ⟨⟨L⟩,⟨backend⟩,⟨honest⟩⟩ := implement C
  exact ⟨P,backend,argument D hf C U L N backend honest⟩

end
end OwfCommit.CertifiedArgument
