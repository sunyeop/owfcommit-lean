import OwfCommit.Arguments.Provers.NativeCompiler
import OwfCommit.Simulation.Implementation.SimulatorBackend
import OwfCommit.OneWayness.InverterTapeTheorem

/-! The argument theorem for a measured false-instance generator, the
canonical response tests, and primitive gate implementations of the
simulator. The generator's private output remains correlated with its
public instance throughout the soundness experiment. -/
namespace OwfCommit.NativeArgument
open ClassicalInteraction PublicHashKey NativeSenderOpening NativeCHVCompiler
open ArgumentReduction ArgumentTheorem RelationExecution VerifiedSimulation
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {M : ComputationModel d}
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧ CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : FiniteGateCompiler.Estimates) (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*(CHVIdealBound.calibration ideal).constant))
  {Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n)}
  (fair : PooledInverterSynthesis.FairInput M Augmented)
  (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ), InverterTapeTheorem.CopyCode J reflectionFor ideal Augmented u sign k a)

local notation "sem" => NativePreparedCommitment.semantics (I := I) (f := f) J efficient
local notation "protocol" => PublicTheorem.protocol I.wire f

include hf width in
/-- Combine wire completeness, soundness for the measured prover family, and simulated views. -/
theorem ofSoundness {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → NPGenerator.Generator R)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G protocol)
    (fast : (sem).uniformClassicalP protocol) (correct : PerfectlyCorrect protocol)
    (hide : StatisticallyHiding (sem).execution protocol) (sound : ∀ A, Negligible
      (fun n => ((NPGenerator.install U gens).machines.falseRuns WireSoundness.verifier).experiment front.toReduction protocol A n true)) :
    CertifiedArgument.Conclusion front.toReduction (NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction backend.clock).time := by
  let D := front.toReduction
  let F₀ := backend.faithfulDilation
  let programs := SampledHonest.programsWith N F₀
  have secure : SourceSimulator.SecureWith (R := R) (CertifiedArgument.views D N F₀) protocol programs.compile :=
    SourceSimulator.of_graph D (V := programs.schedule.model) programs.compile (SampledHonest.compiled_secure N F₀ hide)
  exact {
    efficient := fast
    honestTime := (HonestArgumentCost.protocolAccounting I.wire f D cost width hf.outputLength (ArgumentRealization.wirePolynomial index width)).polynomial
    wireComplete := OperationalArgument.complete_on_wire D protocol correct
    security := {
      complete := fun n _ _ hw => D.repeated_perfectCompleteness protocol correct n hw
      sound := sound
      zeroKnowledge := fun A => ⟨programs.compile A,secure A⟩ }
    compiledViews := secure
    simulatorTime := (SourceSimulator.registerClock D backend.clock).polynomial backend.polynomial }


include hf width in
/-- Assemble the NP argument from commitment security and a verified simulator backend. -/
theorem ofCommitment {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : NPNativeCompiler.ProtocolImplementation front.toReduction U gens lengths J I.wire f)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G protocol)
    (fast : (sem).uniformClassicalP protocol) (correct : PerfectlyCorrect protocol)
    (hide : StatisticallyHiding (sem).execution protocol) (bind : CollapseBinding (sem).execution protocol) :
    CertifiedArgument.Conclusion front.toReduction (NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction backend.clock).time := by
  exact ofSoundness J hf width front index cost U gens N backend fast correct hide
    ((NPNativeCompiler.soundnessSender front.toReduction U gens lengths J I.wire f opening).sound efficient correct bind)

include hf estimates honest width hash fair codes in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : NPNativeCompiler.ProtocolImplementation front.toReduction U gens lengths J I.wire f)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : SZKSimulatorBackend.PrimitiveSynthesis N G protocol) :
    CertifiedArgument.Conclusion front.toReduction (NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.backend.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := InverterTapeTheorem.commitment J reflectionFor ideal fair width hf estimates honest hash codes
  exact ofCommitment J hf width front index cost U gens lengths opening N sim.backend fast correct hide bind

end
end OwfCommit.NativeArgument
