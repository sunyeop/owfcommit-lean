import V19PaddedArgument
import V19NPBinarySender
import V19InverterGateError
import V19SZKPhysicalForward

/-! The commitment and NP argument from instruction-level opening simulations,
native inverter copies with additive gate errors, and the canonical simulator stages. -/
namespace OwfCommit.V19CompiledArgument
open ClassicalInteraction V19PublicKey NativeSenderOpening V19NativeCHVCompiler
open ArgumentReduction ArgumentTheorem RelationExecution VerifiedSimulation Filter
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {M : ComputationModel d}
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧ V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : V19FiniteGateCompiler.Estimates) (honest : efficient (V19PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*(V19CHVIdealBound.calibration ideal).constant))
  {Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n)}
  (fair : V19PooledInverterSynthesis.FairInput M Augmented)
  (average : ∀ (u : J.Program) (sign : Bool) (k a : ℕ), V19InverterGateError.CopyCompilation I f J reflectionFor ideal Augmented u sign k a)

local notation "sem" => V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient
local notation "protocol" => V19PublicTheorem.protocol I.wire f

include hf estimates honest width hash fair average in
theorem ofCanonical {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : V19NPEncodedProgram.Compilation U front.toReduction gens lengths I.wire f J)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : V19SZKForwardBackend.Canonical N G protocol) :
    CertifiedArgument.Conclusion front.toReduction (V19NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.backend.clock).time := by
  apply V19PaddedArgument.argument (ideal := ideal) (J := J) (reflectionFor := reflectionFor)
    (hf := hf) (estimates := estimates) (honest := honest) (width := width) (hash := hash) (fair := fair)
    (codes := fun u sign k a => (average u sign k a).averageCode) front index cost U gens lengths
    (fun A _ => opening.program A) ?_ N sim.toForward
  intro A t
  filter_upwards [V19NPEncodedProgram.Compilation.gap U front.toReduction gens lengths I.wire f J opening A] with n h
  rw [h]
  exact le_add_of_nonneg_right (V19PublicModelAsymptotic.inverse_pos n t).le

variable (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
  V19InverterGateError.LocalCompilation I f J reflectionFor ideal Augmented u sign k a)

include hf estimates honest width hash fair codes in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : V19NPBinarySender.Compilation U front.toReduction gens lengths I.wire f J)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : V19SZKForwardBackend.Canonical N G protocol)
    {H : SimulatorCost.GateSet} (physical : V19SZKPhysicalForward.Realization (H := H) sim) :
    CertifiedArgument.Conclusion front.toReduction (V19NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N (V19SZKPhysicalForward.Realization.backend sim physical).faithfulDilation
      (SourceSimulator.registerClock front.toReduction (V19SZKPhysicalForward.Realization.backend sim physical).clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := V19InverterValidExecution.commitment I f J reflectionFor ideal fair width hf
    estimates honest hash (fun u sign k a => (codes u sign k a).toCopy.averageCode)
  have reduction : V19NPPrecisionSoundness.Realization front.toReduction U gens lengths J I.wire f := by
    apply V19NPStreamReduction.realization front.toReduction U gens lengths I.wire f J (fun A _ => opening.program A)
    intro A t
    filter_upwards [V19NPBinarySender.Compilation.gap U front.toReduction gens lengths I.wire f J opening A] with n h
    rw [h]
    exact le_add_of_nonneg_right (V19PublicModelAsymptotic.inverse_pos n t).le
  exact V19NativeArgument.ofSoundness J hf width front index cost U gens N
    (V19SZKPhysicalForward.Realization.backend sim physical) fast correct hide (reduction.sound efficient correct bind)

end
end OwfCommit.V19CompiledArgument
