import OwfCommit.Protocol.NativeArgument
import OwfCommit.Simulation.Implementation.PhaseBackend
import OwfCommit.OneWayness.InverterValidExecution
import OwfCommit.Arguments.Provers.StreamReduction

/-!
# The graph argument on a padded record register

The match and blank phases are synthesized on the padded register. The argument takes a
description and approximation bounds for the forward computation.
-/
namespace OwfCommit.PaddedArgument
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
  (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ), InverterValidExecution.AverageCode I f J reflectionFor ideal Augmented u sign k a)

local notation "sem" => NativePreparedCommitment.semantics (I := I) (f := f) J efficient
local notation "protocol" => PublicTheorem.protocol I.wire f

include hf estimates honest width hash fair codes in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (program : U.Program → ℕ → J.Program)
    (opening : ∀ A t, ∀ᶠ n in atTop, |NPStreamReduction.expectedGap front.toReduction U gens lengths I.wire f A n| ≤
      |(test (J.circuit protocol (program A t) n) protocol n
        (UniformPublicStop.live I.wire f protocol n)).signedGap protocol n| + inversePower n t)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : SZKPhaseBackend.Forward N G protocol) :
    CertifiedArgument.Conclusion front.toReduction (NPGenerator.install U gens) (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.backend.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := InverterValidExecution.commitment I f J reflectionFor ideal fair width hf estimates honest hash codes
  let reduction := NPStreamReduction.realization front.toReduction U gens lengths I.wire f J program opening
  exact NativeArgument.ofSoundness J hf width front index cost U gens N sim.backend fast correct hide
    (reduction.sound efficient correct bind)

end
end OwfCommit.PaddedArgument
