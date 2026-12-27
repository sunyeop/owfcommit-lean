import OwfCommit.Binding.PaddedArgument
import OwfCommit.Arguments.Provers.BinarySender
import OwfCommit.OneWayness.InverterGateError
import OwfCommit.Simulation.Implementation.PhysicalForward

/-! The commitment and NP argument from instruction-level opening simulations,
native inverter copies with additive gate errors, and the canonical simulator stages. -/
namespace OwfCommit.CompiledArgument
open ClassicalInteraction PublicHashKey NativeSenderOpening NativeCHVCompiler
open ArgumentReduction ArgumentTheorem RelationExecution VerifiedSimulation Filter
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
  (average : ∀ (u : J.Program) (sign : Bool) (k a : ℕ), InverterGateError.CopyCompilation I f J reflectionFor ideal Augmented u sign k a)

local notation "sem" => NativePreparedCommitment.semantics (I := I) (f := f) J efficient
local notation "protocol" => PublicTheorem.protocol I.wire f

include hf estimates honest width hash fair average in
theorem ofCanonical {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : NPEncodedProgram.Compilation U front.toReduction gens lengths I.wire f J)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : SZKForwardBackend.Canonical N G protocol) :
    CertifiedArgument.Conclusion front.toReduction (NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.backend.clock).time := by
  apply PaddedArgument.argument (ideal := ideal) (J := J) (reflectionFor := reflectionFor)
    (hf := hf) (estimates := estimates) (honest := honest) (width := width) (hash := hash) (fair := fair)
    (codes := fun u sign k a => (average u sign k a).averageCode) front index cost U gens lengths
    (fun A _ => opening.program A) ?_ N sim.toForward
  intro A t
  filter_upwards [NPEncodedProgram.Compilation.gap U front.toReduction gens lengths I.wire f J opening A] with n h
  rw [h]
  exact le_add_of_nonneg_right (PublicModelAsymptotic.inverse_pos n t).le

variable (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
  InverterGateError.LocalCompilation I f J reflectionFor ideal Augmented u sign k a)

include hf estimates honest width hash fair codes in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : NPBinarySender.Compilation U front.toReduction gens lengths I.wire f J)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : SZKForwardBackend.Canonical N G protocol)
    {H : SimulatorCost.GateSet} (physical : SZKPhysicalForward.Realization (H := H) sim) :
    CertifiedArgument.Conclusion front.toReduction (NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N (SZKPhysicalForward.Realization.backend sim physical).faithfulDilation
      (SourceSimulator.registerClock front.toReduction (SZKPhysicalForward.Realization.backend sim physical).clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := InverterValidExecution.commitment I f J reflectionFor ideal fair width hf
    estimates honest hash (fun u sign k a => (codes u sign k a).toCopy.averageCode)
  have reduction : NPPrecisionSoundness.Realization front.toReduction U gens lengths J I.wire f := by
    apply NPStreamReduction.realization front.toReduction U gens lengths I.wire f J (fun A _ => opening.program A)
    intro A t
    filter_upwards [NPBinarySender.Compilation.gap U front.toReduction gens lengths I.wire f J opening A] with n h
    rw [h]
    exact le_add_of_nonneg_right (PublicModelAsymptotic.inverse_pos n t).le
  exact NativeArgument.ofSoundness J hf width front index cost U gens N
    (SZKPhysicalForward.Realization.backend sim physical) fast correct hide (reduction.sound efficient correct bind)

end
end OwfCommit.CompiledArgument
