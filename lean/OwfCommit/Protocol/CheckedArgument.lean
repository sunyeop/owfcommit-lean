import OwfCommit.Protocol.CheckedCommitment
import OwfCommit.Opening.Framing.Hardware
import OwfCommit.Simulation.LocalCorrectness.Calls
import OwfCommit.Protocol.MeasuredArgument
import OwfCommit.Simulation.MatchedColumnSimulator
import OwfCommit.Simulation.PhaseCompiler.Endpoint

/-! Derive the time-bounded security statement using the native CHV bound
and finite hardware checks. This theorem is conditional on those checks. -/
namespace OwfCommit.CheckedArgument

open Filter ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open OpeningFramingHardware CheckedCommitment
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "sender" => SenderMachine.interpreter
local notation "protocol" => PublicTheorem.protocol I.wire f
local notation "verifiers" => InputSizedVerifier.compactPrograms I f
local notation "wire" => (verifiers).toWire
  (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
local notation "tree" => InputSizedVerifier.compactTree I f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop}
  (honest : efficient (PublicTheorem.protocol I.wire f)) (width : HonestArgumentCost.Polynomial F.input)
  (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) (ExtractionBoundEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf honest width target emitters in
/-- The global opening transfer and negligible simulator error witnesses
are constructed here. Only initialized columns enter the overlap test. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (opening : ∀ (A : SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧
        Nonempty (Calls (UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (G : MeasuredSimulator.Generated wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (G.program A J).bits),
        ‖1 - LocalSimulation.pathOverlap (tree A J) L (G.program A J) fit (G.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) verifiers
      (MeasuredBranchSimulator.rounds protocol G) (SourceSimulator.registerClock front.toReduction G.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ :=
    CheckedCommitment.native I f hf honest width target emitters
  have transfer := binary_transfer front.toReduction I.wire f opening
  have calls := LocalSimulation.byCalls_of_overlap I f G overlap
  have accuracy := MatchedColumnSimulator.measured_of_columns _ G
    (InputSizedVerifier.compact_accuracy I f G calls)
  exact MeasuredArgument.argumentFromCommitment I f sender width front hf.outputLength
    fast correct hide bind index cost (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      sender I.wire f efficient) _ _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hidden => MeasuredBranchSimulator.guarantee _ G hidden accuracy)

include hf honest width target emitters in
/-- Generate both exact phase lists and the full bounded compiler internally. -/
theorem argumentFromForward {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (opening : ∀ (A : SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧
        Nonempty (Calls (UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : RewindCompilerEndpoint.Forward wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (D.program A J).bits),
        ‖1 - LocalSimulation.pathOverlap (tree A J) L (D.program A J) fit (D.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) verifiers
      (MeasuredBranchSimulator.rounds protocol (RewindCompilerEndpoint.generated D))
      (SourceSimulator.registerClock front.toReduction (RewindCompilerEndpoint.generated D).clock).time :=
  argument I f hf honest width target emitters front index cost opening
    (RewindCompilerEndpoint.generated D) overlap

end
end OwfCommit.CheckedArgument
