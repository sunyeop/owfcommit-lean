import OwfCommit.Protocol.MeasuredArgument
import OwfCommit.Simulation.MatchedColumnSimulator
import OwfCommit.Circuits.AdaptiveControl.AdaptiveRoundCompilation
import OwfCommit.Circuits.AdaptiveControl.AdaptiveRoundWorkspace
import OwfCommit.Arguments.Verifiers.InputSizedVerifierWorkspace
import OwfCommit.Opening.ExactOpeningCompiler
import OwfCommit.Opening.OpeningCoinSender
import OwfCommit.Arguments.Verifiers.ProtocolVerifier
import OwfCommit.Arguments.Verifiers.ActiveVerifierQuantumPublic
import OwfCommit.Opening.OpeningMachineSender

/-!
# Commitment and argument reductions with explicit implementation hypotheses

The sender and prover are finite quantum programs. The lemmas separate the
correctness of the opening reduction from the accuracy and resource bounds
required of a verifier simulator. Some conclusions concern workspace alone,
while others also bound running time.
-/
namespace OwfCommit.CircuitArgument
open ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
open SharedOpeningProgram
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop} (estimates : FiniteGateCompiler.Estimates)
  (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (inCode : FairTapeMachine.WidthCode F.input) (outCode : FairTapeMachine.WidthCode F.output)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) ideal).constant))
  (inverters : ∀ (u : SenderMachine.Program) (sign : Bool) (k a : ℕ),
    CandidateDilation.Certificate I f SenderMachine.interpreter
      (SenderReflection.finiteFor I f SenderMachine.interpreter) ideal u sign k a)

include hf honest estimates width inCode outCode hash inverters in
theorem commitment : efficient (PublicTheorem.protocol I.wire f) ∧ TrafficArgument.Commitment I f SenderMachine.interpreter :=
  MeasuredArgument.commitment I f SenderMachine.interpreter ideal hf estimates honest width inCode outCode hash inverters

include hf honest estimates width inCode outCode hash inverters in
theorem argumentApprox {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    {openingGates : SimulatorCost.GateSet}
    (opening : GateOpening.FixedCompilation front.toReduction (uniformFamily R) uniformGenerators
      uniformGenerator_polynomial SenderMachine.interpreter I.wire f openingGates)
    (N : TrafficArgument.Verifiers)
    (physical : MeasuredSimulator.Registration
      (N.toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f))
      (PublicTheorem.protocol I.wire f)) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  MeasuredArgument.argument I f SenderMachine.interpreter ideal hf estimates honest width inCode outCode
    hash inverters front index cost (uniformFamily R) uniformGenerators uniformGenerator_polynomial opening N physical

include hf honest estimates width inCode outCode hash inverters in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : ExactOpeningCompiler.Implements front.toReduction I.wire f)
    (N : TrafficArgument.Verifiers)
    (physical : MeasuredSimulator.Registration
      (N.toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f))
      (PublicTheorem.protocol I.wire f)) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time := by
  let L := ExactOpeningCompiler.reduction front.toReduction I.wire f width hf.outputLength opening
  exact argumentApprox I f ideal hf estimates honest width inCode outCode hash inverters
    front index cost L.gateCompilation N physical

include hf honest estimates width inCode outCode hash inverters in
/-- A non-negligible positive edge gap must yield one fixed sender with
inverse-polynomial gap on infinitely many of the same lengths. -/
theorem argumentOfTransfer {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningAdvantage.FrequentlyTransfers front.toReduction (uniformFamily R) uniformGenerators
      uniformGenerator_polynomial SenderMachine.interpreter I.wire f)
    (N : TrafficArgument.Verifiers)
    (physical : MeasuredSimulator.Registration
      (N.toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f))
      (PublicTheorem.protocol I.wire f)) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  MeasuredArgument.argumentOfBinding I f SenderMachine.interpreter ideal hf estimates honest width inCode outCode
    hash inverters front index cost (uniformFamily R) uniformGenerators
    (opening.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      SenderMachine.interpreter I.wire f efficient) N physical

include hf honest estimates width inCode outCode hash inverters in
/-- Compare the actual sender with the concrete graph reduction that uses physical fair coins. -/
theorem argumentFromOpeningScores {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningCoinSender.Compiles front.toReduction I.wire f SenderMachine.interpreter)
    (N : TrafficArgument.Verifiers)
    (physical : MeasuredSimulator.Registration
      (N.toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f))
      (PublicTheorem.protocol I.wire f)) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  argumentOfTransfer I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    (OpeningCoinSender.transfer front.toReduction I.wire f SenderMachine.interpreter opening) N physical

include hf honest estimates width inCode outCode hash inverters in
/-- For an arbitrary verifier family, it suffices to approximate the successful
output of the forward computation on tests with a reference system. -/
theorem argumentFromMeasuredBranches {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter)
    (N : TrafficArgument.Verifiers)
    (G : MeasuredSimulator.Generated
      (N.toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)))
    (measured : MeasuredBranchSimulator.Measured (PublicTheorem.protocol I.wire f) G) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N
      (MeasuredBranchSimulator.rounds (PublicTheorem.protocol I.wire f) G)
      (SourceSimulator.registerClock front.toReduction G.clock).time := by
  have transferred := OpeningCoinSender.transfer front.toReduction I.wire f SenderMachine.interpreter
    ((OpeningMachineSender.compiles_iff front.toReduction I.wire f SenderMachine.interpreter).mp opening)
  exact MeasuredArgument.argumentOfGuarantee I f SenderMachine.interpreter ideal hf estimates honest width
    inCode outCode hash inverters front index cost (uniformFamily R) uniformGenerators
    (transferred.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      SenderMachine.interpreter I.wire f efficient) N _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hide => MeasuredBranchSimulator.guarantee _ G hide measured)

/-- Verifiers that abort and run their fixed physical channel on the private memory. -/
def abortingVerifiers : TrafficArgument.Verifiers :=
  CompactVerifier.Programs.ofWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
    OperationalVerifier.native

def abortingSimulator : MeasuredSimulator.Registration
    ((abortingVerifiers I f).toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f))
    (PublicTheorem.protocol I.wire f) := by
  rw [abortingVerifiers,CompactVerifier.Programs.toWire_ofWire]
  exact ProtocolVerifier.registrationFor _

include hf honest estimates width inCode outCode hash inverters in
/-- This class requires no separately supplied verifier implementation. -/
theorem argumentForAbortingVerifiers {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningCoinSender.Compiles front.toReduction I.wire f SenderMachine.interpreter) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (abortingVerifiers I f) (abortingSimulator I f).rounds
      (SourceSimulator.registerClock front.toReduction (abortingSimulator I f).clock).time :=
  argumentFromOpeningScores I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening (abortingVerifiers I f) (abortingSimulator I f)

include hf honest estimates width inCode outCode hash inverters in
/-- Verifiers in this class complete the commitments and obtain their challenge by measuring a private environment. -/
theorem argumentForMeasuredChallenges {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (ActiveVerifierQuantumPublic.programs I f) (ActiveVerifierQuantumPublic.registration I f).rounds
      (SourceSimulator.registerClock front.toReduction (ActiveVerifierQuantumPublic.registration I f).clock).time :=
  argumentFromOpeningScores I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    ((OpeningMachineSender.compiles_iff front.toReduction I.wire f SenderMachine.interpreter).mp opening)
    (ActiveVerifierQuantumPublic.programs I f) (ActiveVerifierQuantumPublic.registration I f)

attribute [local irreducible] AdaptiveVerifierProgram.compactPrograms

include hf honest estimates width inCode outCode hash inverters in
/-- The verifier's adaptive operations are interpreted from its two finite tables.
For the simulator, comparing successful columns on the private system suffices. -/
theorem argumentForAdaptiveVerifiers {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter)
    (G : MeasuredSimulator.Generated ((AdaptiveVerifierProgram.compactPrograms I f).toWire
      (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)))
    (accuracy : MatchedColumnSimulator.Approximates (PublicTheorem.protocol I.wire f) G) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (AdaptiveVerifierProgram.compactPrograms I f)
      (MeasuredBranchSimulator.rounds (PublicTheorem.protocol I.wire f) G)
      (SourceSimulator.registerClock front.toReduction G.clock).time :=
  argumentFromMeasuredBranches I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening (AdaptiveVerifierProgram.compactPrograms I f) G (MatchedColumnSimulator.measured_of_columns _ G accuracy)

include hf honest estimates width inCode outCode hash inverters in
/--
Use the adaptive verifier to define the target round experiment. Accuracy
follows from the per-call and routing bounds for a simulator that records
the individual measurement outcomes.
-/
theorem argumentFromAdaptiveCalls {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (PublicTheorem.protocol I.wire f))
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter)
    (G : MeasuredSimulator.Generated ((AdaptiveVerifierProgram.compactPrograms I f).toWire
      (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)))
    (implementation : AdaptiveRoundCompilation.ByCalls (AdaptiveRoundCompilation.compactTree I f) G) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (AdaptiveVerifierProgram.compactPrograms I f)
      (MeasuredBranchSimulator.rounds (PublicTheorem.protocol I.wire f) G)
      (SourceSimulator.registerClock front.toReduction G.clock).time :=
  argumentForAdaptiveVerifiers I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening G (AdaptiveRoundCompilation.compact_accuracy I f G implementation)

section Workspace
attribute [local semireducible] AdaptiveVerifierProgram.compactPrograms
set_option backward.isDefEq.respectTransparency false
local notation "P" => PublicTheorem.protocol I.wire f
local notation "codec" => TrafficCalendar.codec I.wire f
local notation "idealRounds" => AdaptiveRoundWorkspace.dilation I f
local notation "programs" => (AdaptiveVerifierProgram.compactPrograms I f).withSimulator
  codec (TrafficArgument.incoming I f) idealRounds

private theorem securityOfSimulation (efficient : BitProtocol → Prop)
    (certified : TrafficArgument.Commitment I f SenderMachine.interpreter) {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter)
    (W : RelationViewModel) (sim : W.StatisticalSimulation P R) :
    ArgumentSecurity front.toReduction
      (CompactGraph.falseRuns codec (NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) W P := by
  have correct := PublicTheorem.perfectlyCorrect I.wire f
  have binding := (CompactPrograms.binding_compact codec P SenderMachine.interpreter efficient
    (UniformPublicStop.live I.wire f)).mp certified.collapseBinding
  have transfer := OpeningCoinSender.transfer front.toReduction I.wire f SenderMachine.interpreter
    ((OpeningMachineSender.compiles_iff front.toReduction I.wire f SenderMachine.interpreter).mp opening)
  refine ⟨fun n _ _ hw => front.toReduction.repeated_perfectCompleteness P correct n hw,?_,sim⟩
  rw [CompactGraph.falseRuns_eq]
  exact transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
    SenderMachine.interpreter I.wire f efficient correct binding

include hf honest estimates width inCode outCode hash inverters in
/-- Completeness, computational soundness and statistical simulation for the adaptive
verifier come with a polynomial round workspace. This conclusion has no gate-time
claim for the simulator and therefore takes no simulator compiler as an input. -/
theorem argumentWithPolynomialWorkspace {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter) :
    ArgumentSecurity front.toReduction
      (CompactGraph.falseRuns codec (NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) (CompiledViews.model front.toReduction (programs).schedule.model) P ∧
      ∀ A : AdaptiveVerifierProgram.Program, ∃ c k : ℕ, ∀ J : GuessCircuitCost.Round,
        Nat.clog 2 (((idealRounds).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  obtain ⟨secure,space⟩ := AdaptiveRoundWorkspace.simulation I f front.toReduction width hf.outputLength
  exact ⟨securityOfSimulation I f efficient
    (commitment I f ideal hf estimates honest width inCode outCode hash inverters).2 front opening _
    (fun A => ⟨(programs).compile A,secure A⟩),space⟩

local notation "inputRounds" => InputSizedVerifier.dilation I f
local notation "inputPrograms" => (InputSizedVerifier.compactPrograms I f).withSimulator
  codec (TrafficArgument.incoming I f) inputRounds

include hf honest estimates width inCode outCode hash inverters in
/-- The verifier's two fixed instruction tables may use the graph and private
register sizes in their clock. The statistical simulation has polynomial workspace. -/
theorem argumentWithInputSizedWorkspace {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter) :
    ArgumentSecurity front.toReduction
      (CompactGraph.falseRuns codec (NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) (CompiledViews.model front.toReduction (inputPrograms).schedule.model) P ∧
      ∀ A : AdaptiveVerifierProgram.Program, ∃ c k : ℕ, ∀ J : GuessCircuitCost.Round,
        Nat.clog 2 (((inputRounds).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  obtain ⟨secure,space⟩ := InputSizedVerifier.simulation I f front.toReduction width hf.outputLength
  exact ⟨securityOfSimulation I f efficient
    (commitment I f ideal hf estimates honest width inCode outCode hash inverters).2 front opening _
    (fun A => ⟨(inputPrograms).compile A,secure A⟩),space⟩

include hf honest estimates width inCode outCode hash inverters in
/-- A physical simulator for the input-sized verifier can be certified by
its per-call and routing bounds under the same round convention. -/
theorem argumentFromInputSizedCalls {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts P)
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter)
    (G : MeasuredSimulator.Generated ((InputSizedVerifier.compactPrograms I f).toWire
      codec (TrafficArgument.incoming I f)))
    (implementation : AdaptiveRoundCompilation.ByCalls (InputSizedVerifier.compactTree I f) G) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (InputSizedVerifier.compactPrograms I f)
      (MeasuredBranchSimulator.rounds P G) (SourceSimulator.registerClock front.toReduction G.clock).time :=
  argumentFromMeasuredBranches I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening (InputSizedVerifier.compactPrograms I f) G
    (MatchedColumnSimulator.measured_of_columns _ G (InputSizedVerifier.compact_accuracy I f G implementation))

open private OwfCommit.TrafficArgument.compactOfNative from OwfCommit.Protocol.Traffic.TrafficArgument

include hf honest estimates width hash in
/-- Native inversion need only be reproduced on the measured average over
genuine challenge tapes. This criterion avoids allocating one qubit address
space for all formal Kraus indices of a complete pooled experiment. -/
theorem argumentFromAverageInversion {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (codes : ∀ (u : SenderMachine.Program) (sign : Bool) (k a : ℕ),
      InverterValidExecution.AverageCode I f SenderMachine.interpreter
        (SenderReflection.finiteFor I f SenderMachine.interpreter) ideal
        (FairTapeMachine.augmented UniformInverter.backend d) u sign k a)
    (opening : OpeningMachineSender.Compiles front.toReduction I.wire f SenderMachine.interpreter) :
    TrafficArgument.Commitment I f SenderMachine.interpreter ∧
    ArgumentSecurity front.toReduction
      (CompactGraph.falseRuns codec (NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) (CompiledViews.model front.toReduction (inputPrograms).schedule.model) P ∧
      ∀ A : AdaptiveVerifierProgram.Program, ∃ c k : ℕ, ∀ J : GuessCircuitCost.Round,
        Nat.clog 2 (((inputRounds).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  obtain ⟨_,correct,hide,bind⟩ := InverterValidExecution.commitment I f SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter) ideal
    (FairTapeMachine.fairInput hf.outputLength) width hf estimates honest hash codes
  have certified := OwfCommit.TrafficArgument.compactOfNative I f SenderMachine.interpreter
    (efficient := efficient) correct hide bind
  obtain ⟨secure,space⟩ := InputSizedVerifier.simulation I f front.toReduction width hf.outputLength
  exact ⟨certified,securityOfSimulation I f efficient certified front opening _
    (fun A => ⟨(inputPrograms).compile A, secure A⟩),space⟩

include hf honest estimates width hash in
/--
Combine average inversion on genuine inputs, transfer of nonnegligible
opening bias and a per-call implementation of the simulator. Together
these hypotheses yield the argument guarantees and a simulator clock.
-/
theorem argumentFromAverageAndCalls {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (codes : ∀ (u : SenderMachine.Program) (sign : Bool) (k a : ℕ),
      InverterValidExecution.AverageCode I f SenderMachine.interpreter
        (SenderReflection.finiteFor I f SenderMachine.interpreter) ideal
        (FairTapeMachine.augmented UniformInverter.backend d) u sign k a)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts P)
    (opening : OpeningAdvantage.FrequentlyTransfers front.toReduction (uniformFamily R) uniformGenerators
      uniformGenerator_polynomial SenderMachine.interpreter I.wire f)
    (G : MeasuredSimulator.Generated ((InputSizedVerifier.compactPrograms I f).toWire
      codec (TrafficArgument.incoming I f)))
    (implementation : AdaptiveRoundCompilation.ByCalls (InputSizedVerifier.compactTree I f) G) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (InputSizedVerifier.compactPrograms I f)
      (MeasuredBranchSimulator.rounds P G) (SourceSimulator.registerClock front.toReduction G.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := InverterValidExecution.commitment I f SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter) ideal
    (FairTapeMachine.fairInput hf.outputLength) width hf estimates honest hash codes
  have accuracy := MatchedColumnSimulator.measured_of_columns _ G (InputSizedVerifier.compact_accuracy I f G implementation)
  exact MeasuredArgument.argumentFromCommitment I f SenderMachine.interpreter width front hf.outputLength
    fast correct hide bind index cost (uniformFamily R) uniformGenerators
    (opening.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      SenderMachine.interpreter I.wire f efficient) _ _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hidden => MeasuredBranchSimulator.guarantee _ G hidden accuracy)

end Workspace
end
end OwfCommit.CircuitArgument
