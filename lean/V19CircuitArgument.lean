import V19MeasuredArgument
import V19MatchedColumnSimulator
import V19AdaptiveRoundCompilation
import V19AdaptiveRoundWorkspace
import V19InputSizedVerifierWorkspace
import V19ExactOpeningCompiler
import V19OpeningCoinSender
import V19ProtocolVerifier
import V19ActiveVerifierQuantumPublic
import V19OpeningMachineSender

/-! Commitments and arguments for independently specified finite quantum
sender and prover programs, with a physically generated verifier simulator. -/
namespace OwfCommit.V19CircuitArgument
open ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
open V19SharedOpeningProgram
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop} (estimates : V19FiniteGateCompiler.Estimates)
  (honest : efficient (V19PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (inCode : V19FairTapeMachine.WidthCode F.input) (outCode : V19FairTapeMachine.WidthCode F.output)
  (hash : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) ideal).constant))
  (inverters : ∀ (u : V19UniformSender.Program) (sign : Bool) (k a : ℕ),
    V19CandidateDilation.Certificate I f V19UniformSender.interpreter
      (V19SenderReflection.finiteFor I f V19UniformSender.interpreter) ideal u sign k a)

include hf honest estimates width inCode outCode hash inverters in
theorem commitment : efficient (V19PublicTheorem.protocol I.wire f) ∧ V19TrafficArgument.Commitment I f V19UniformSender.interpreter :=
  V19MeasuredArgument.commitment I f V19UniformSender.interpreter ideal hf estimates honest width inCode outCode hash inverters

include hf honest estimates width inCode outCode hash inverters in
theorem argumentApprox {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    {openingGates : SimulatorCost.GateSet}
    (opening : V19GateOpening.FixedCompilation front.toReduction (uniformFamily R) uniformGenerators
      uniformGenerator_polynomial V19UniformSender.interpreter I.wire f openingGates)
    (N : V19TrafficArgument.Verifiers)
    (physical : V19MeasuredSimulator.Registration
      (N.toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f))
      (V19PublicTheorem.protocol I.wire f)) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  V19MeasuredArgument.argument I f V19UniformSender.interpreter ideal hf estimates honest width inCode outCode
    hash inverters front index cost (uniformFamily R) uniformGenerators uniformGenerator_polynomial opening N physical

include hf honest estimates width inCode outCode hash inverters in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19ExactOpeningCompiler.Implements front.toReduction I.wire f)
    (N : V19TrafficArgument.Verifiers)
    (physical : V19MeasuredSimulator.Registration
      (N.toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f))
      (V19PublicTheorem.protocol I.wire f)) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time := by
  let L := V19ExactOpeningCompiler.reduction front.toReduction I.wire f width hf.outputLength opening
  exact argumentApprox I f ideal hf estimates honest width inCode outCode hash inverters
    front index cost L.gateCompilation N physical

include hf honest estimates width inCode outCode hash inverters in
/-- A non-negligible positive edge gap must yield one fixed sender with
inverse-polynomial gap on infinitely many of the same lengths. -/
theorem argumentOfTransfer {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningAdvantage.FrequentlyTransfers front.toReduction (uniformFamily R) uniformGenerators
      uniformGenerator_polynomial V19UniformSender.interpreter I.wire f)
    (N : V19TrafficArgument.Verifiers)
    (physical : V19MeasuredSimulator.Registration
      (N.toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f))
      (V19PublicTheorem.protocol I.wire f)) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  V19MeasuredArgument.argumentOfBinding I f V19UniformSender.interpreter ideal hf estimates honest width inCode outCode
    hash inverters front index cost (uniformFamily R) uniformGenerators
    (opening.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      V19UniformSender.interpreter I.wire f efficient) N physical

include hf honest estimates width inCode outCode hash inverters in
/-- Compare the actual sender with the concrete graph reduction that uses physical fair coins. -/
theorem argumentFromOpeningScores {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningCoinSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter)
    (N : V19TrafficArgument.Verifiers)
    (physical : V19MeasuredSimulator.Registration
      (N.toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f))
      (V19PublicTheorem.protocol I.wire f)) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  argumentOfTransfer I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    (V19OpeningCoinSender.transfer front.toReduction I.wire f V19UniformSender.interpreter opening) N physical

include hf honest estimates width inCode outCode hash inverters in
/-- For an arbitrary verifier family, it suffices to approximate the successful
output of the forward computation on tests with a reference system. -/
theorem argumentFromMeasuredBranches {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter)
    (N : V19TrafficArgument.Verifiers)
    (G : V19MeasuredSimulator.Generated
      (N.toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)))
    (measured : V19MeasuredBranchSimulator.Measured (V19PublicTheorem.protocol I.wire f) G) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N
      (V19MeasuredBranchSimulator.rounds (V19PublicTheorem.protocol I.wire f) G)
      (SourceSimulator.registerClock front.toReduction G.clock).time := by
  have transferred := V19OpeningCoinSender.transfer front.toReduction I.wire f V19UniformSender.interpreter
    ((V19OpeningMachineSender.compiles_iff front.toReduction I.wire f V19UniformSender.interpreter).mp opening)
  exact V19MeasuredArgument.argumentOfGuarantee I f V19UniformSender.interpreter ideal hf estimates honest width
    inCode outCode hash inverters front index cost (uniformFamily R) uniformGenerators
    (transferred.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      V19UniformSender.interpreter I.wire f efficient) N _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hide => V19MeasuredBranchSimulator.guarantee _ G hide measured)

/-- Verifiers that abort and run their fixed physical channel on the private memory. -/
def abortingVerifiers : V19TrafficArgument.Verifiers :=
  V19CompactVerifier.Programs.ofWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)
    V19OperationalVerifier.native

def abortingSimulator : V19MeasuredSimulator.Registration
    ((abortingVerifiers I f).toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f))
    (V19PublicTheorem.protocol I.wire f) := by
  rw [abortingVerifiers,V19CompactVerifier.Programs.toWire_ofWire]
  exact V19ProtocolVerifier.registrationFor _

include hf honest estimates width inCode outCode hash inverters in
/-- This class requires no separately supplied verifier implementation. -/
theorem argumentForAbortingVerifiers {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningCoinSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (abortingVerifiers I f) (abortingSimulator I f).rounds
      (SourceSimulator.registerClock front.toReduction (abortingSimulator I f).clock).time :=
  argumentFromOpeningScores I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening (abortingVerifiers I f) (abortingSimulator I f)

include hf honest estimates width inCode outCode hash inverters in
/-- Verifiers in this class complete the commitments and obtain their challenge by measuring a private environment. -/
theorem argumentForMeasuredChallenges {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (V19ActiveVerifierQuantumPublic.programs I f) (V19ActiveVerifierQuantumPublic.registration I f).rounds
      (SourceSimulator.registerClock front.toReduction (V19ActiveVerifierQuantumPublic.registration I f).clock).time :=
  argumentFromOpeningScores I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    ((V19OpeningMachineSender.compiles_iff front.toReduction I.wire f V19UniformSender.interpreter).mp opening)
    (V19ActiveVerifierQuantumPublic.programs I f) (V19ActiveVerifierQuantumPublic.registration I f)

attribute [local irreducible] V19AdaptiveVerifierProgram.compactPrograms

include hf honest estimates width inCode outCode hash inverters in
/-- The verifier's adaptive operations are interpreted from its two finite tables.
For the simulator, comparing successful columns on the private system suffices. -/
theorem argumentForAdaptiveVerifiers {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter)
    (G : V19MeasuredSimulator.Generated ((V19AdaptiveVerifierProgram.compactPrograms I f).toWire
      (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)))
    (accuracy : V19MatchedColumnSimulator.Approximates (V19PublicTheorem.protocol I.wire f) G) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (V19AdaptiveVerifierProgram.compactPrograms I f)
      (V19MeasuredBranchSimulator.rounds (V19PublicTheorem.protocol I.wire f) G)
      (SourceSimulator.registerClock front.toReduction G.clock).time :=
  argumentFromMeasuredBranches I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening (V19AdaptiveVerifierProgram.compactPrograms I f) G (V19MatchedColumnSimulator.measured_of_columns _ G accuracy)

include hf honest estimates width inCode outCode hash inverters in
/-- The native side of the simulator comparison is computed from the
adaptive verifier and the v19 experiment. The compiler records and routes
fine outcomes and needs only the resulting per-call and routing bounds. -/
theorem argumentFromAdaptiveCalls {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter)
    (G : V19MeasuredSimulator.Generated ((V19AdaptiveVerifierProgram.compactPrograms I f).toWire
      (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)))
    (implementation : V19AdaptiveRoundCompilation.ByCalls (V19AdaptiveRoundCompilation.compactTree I f) G) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (V19AdaptiveVerifierProgram.compactPrograms I f)
      (V19MeasuredBranchSimulator.rounds (V19PublicTheorem.protocol I.wire f) G)
      (SourceSimulator.registerClock front.toReduction G.clock).time :=
  argumentForAdaptiveVerifiers I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening G (V19AdaptiveRoundCompilation.compact_accuracy I f G implementation)

section Workspace
attribute [local semireducible] V19AdaptiveVerifierProgram.compactPrograms
set_option backward.isDefEq.respectTransparency false
local notation "P" => V19PublicTheorem.protocol I.wire f
local notation "codec" => V19TrafficCalendar.codec I.wire f
local notation "idealRounds" => V19AdaptiveRoundWorkspace.dilation I f
local notation "programs" => (V19AdaptiveVerifierProgram.compactPrograms I f).withSimulator
  codec (V19TrafficArgument.incoming I f) idealRounds

private theorem securityOfSimulation (efficient : BitProtocol → Prop)
    (certified : V19TrafficArgument.Commitment I f V19UniformSender.interpreter) {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter)
    (W : RelationViewModel) (sim : W.StatisticalSimulation P R) :
    ArgumentSecurity front.toReduction
      (V19CompactGraph.falseRuns codec (V19NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) W P := by
  have correct := V19PublicTheorem.perfectlyCorrect I.wire f
  have binding := (V19CompactPrograms.binding_compact codec P V19UniformSender.interpreter efficient
    (V19UniformPublicStop.live I.wire f)).mp certified.collapseBinding
  have transfer := V19OpeningCoinSender.transfer front.toReduction I.wire f V19UniformSender.interpreter
    ((V19OpeningMachineSender.compiles_iff front.toReduction I.wire f V19UniformSender.interpreter).mp opening)
  refine ⟨fun n _ _ hw => front.toReduction.repeated_perfectCompleteness P correct n hw,?_,sim⟩
  rw [V19CompactGraph.falseRuns_eq]
  exact transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
    V19UniformSender.interpreter I.wire f efficient correct binding

include hf honest estimates width inCode outCode hash inverters in
/-- Completeness, computational soundness and statistical simulation for the adaptive
verifier come with a polynomial round workspace. This conclusion has no gate-time
claim for the simulator and therefore takes no simulator compiler as an input. -/
theorem argumentWithPolynomialWorkspace {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter) :
    ArgumentSecurity front.toReduction
      (V19CompactGraph.falseRuns codec (V19NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) (CompiledViews.model front.toReduction (programs).schedule.model) P ∧
      ∀ A : V19AdaptiveVerifierProgram.Program, ∃ c k : ℕ, ∀ J : GuessCircuitCost.Round,
        Nat.clog 2 (((idealRounds).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  obtain ⟨secure,space⟩ := V19AdaptiveRoundWorkspace.simulation I f front.toReduction width hf.outputLength
  exact ⟨securityOfSimulation I f efficient
    (commitment I f ideal hf estimates honest width inCode outCode hash inverters).2 front opening _
    (fun A => ⟨(programs).compile A,secure A⟩),space⟩

local notation "inputRounds" => V19InputSizedVerifier.dilation I f
local notation "inputPrograms" => (V19InputSizedVerifier.compactPrograms I f).withSimulator
  codec (V19TrafficArgument.incoming I f) inputRounds

include hf honest estimates width inCode outCode hash inverters in
/-- The verifier's two fixed instruction tables may use the graph and private
register sizes in their clock. The statistical simulation has polynomial workspace. -/
theorem argumentWithInputSizedWorkspace {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter) :
    ArgumentSecurity front.toReduction
      (V19CompactGraph.falseRuns codec (V19NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) (CompiledViews.model front.toReduction (inputPrograms).schedule.model) P ∧
      ∀ A : V19AdaptiveVerifierProgram.Program, ∃ c k : ℕ, ∀ J : GuessCircuitCost.Round,
        Nat.clog 2 (((inputRounds).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  obtain ⟨secure,space⟩ := V19InputSizedVerifier.simulation I f front.toReduction width hf.outputLength
  exact ⟨securityOfSimulation I f efficient
    (commitment I f ideal hf estimates honest width inCode outCode hash inverters).2 front opening _
    (fun A => ⟨(inputPrograms).compile A,secure A⟩),space⟩

include hf honest estimates width inCode outCode hash inverters in
/-- A physical simulator for the input-sized verifier can be certified by
its per-call and routing bounds under the same round convention. -/
theorem argumentFromInputSizedCalls {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts P)
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter)
    (G : V19MeasuredSimulator.Generated ((V19InputSizedVerifier.compactPrograms I f).toWire
      codec (V19TrafficArgument.incoming I f)))
    (implementation : V19AdaptiveRoundCompilation.ByCalls (V19InputSizedVerifier.compactTree I f) G) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (V19InputSizedVerifier.compactPrograms I f)
      (V19MeasuredBranchSimulator.rounds P G) (SourceSimulator.registerClock front.toReduction G.clock).time :=
  argumentFromMeasuredBranches I f ideal hf estimates honest width inCode outCode hash inverters front index cost
    opening (V19InputSizedVerifier.compactPrograms I f) G
    (V19MatchedColumnSimulator.measured_of_columns _ G (V19InputSizedVerifier.compact_accuracy I f G implementation))

open private OwfCommit.V19TrafficArgument.compactOfNative from V19TrafficArgument

include hf honest estimates width hash in
/-- Native inversion need only be reproduced on the measured average over
genuine challenge tapes. This criterion avoids allocating one qubit address
space for all formal Kraus indices of a complete pooled experiment. -/
theorem argumentFromAverageInversion {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (codes : ∀ (u : V19UniformSender.Program) (sign : Bool) (k a : ℕ),
      V19InverterValidExecution.AverageCode I f V19UniformSender.interpreter
        (V19SenderReflection.finiteFor I f V19UniformSender.interpreter) ideal
        (V19FairTapeMachine.augmented V19UniformInverter.backend d) u sign k a)
    (opening : V19OpeningMachineSender.Compiles front.toReduction I.wire f V19UniformSender.interpreter) :
    V19TrafficArgument.Commitment I f V19UniformSender.interpreter ∧
    ArgumentSecurity front.toReduction
      (V19CompactGraph.falseRuns codec (V19NPGenerator.install (uniformFamily R) uniformGenerators).machines
        WireSoundness.verifier) (CompiledViews.model front.toReduction (inputPrograms).schedule.model) P ∧
      ∀ A : V19AdaptiveVerifierProgram.Program, ∃ c k : ℕ, ∀ J : GuessCircuitCost.Round,
        Nat.clog 2 (((inputRounds).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  obtain ⟨_,correct,hide,bind⟩ := V19InverterValidExecution.commitment I f V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter) ideal
    (V19FairTapeMachine.fairInput hf.outputLength) width hf estimates honest hash codes
  have certified := OwfCommit.V19TrafficArgument.compactOfNative I f V19UniformSender.interpreter
    (efficient := efficient) correct hide bind
  obtain ⟨secure,space⟩ := V19InputSizedVerifier.simulation I f front.toReduction width hf.outputLength
  exact ⟨certified,securityOfSimulation I f efficient certified front opening _
    (fun A => ⟨(inputPrograms).compile A, secure A⟩),space⟩

include hf honest estimates width hash in
/-- A single conditional statement for the paper's full conclusion, including
polynomial simulator time. The inversion comparison is averaged over genuine
inputs and the opening reduction only has to preserve nonnegligible bias. -/
theorem argumentFromAverageAndCalls {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (codes : ∀ (u : V19UniformSender.Program) (sign : Bool) (k a : ℕ),
      V19InverterValidExecution.AverageCode I f V19UniformSender.interpreter
        (V19SenderReflection.finiteFor I f V19UniformSender.interpreter) ideal
        (V19FairTapeMachine.augmented V19UniformInverter.backend d) u sign k a)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts P)
    (opening : V19OpeningAdvantage.FrequentlyTransfers front.toReduction (uniformFamily R) uniformGenerators
      uniformGenerator_polynomial V19UniformSender.interpreter I.wire f)
    (G : V19MeasuredSimulator.Generated ((V19InputSizedVerifier.compactPrograms I f).toWire
      codec (V19TrafficArgument.incoming I f)))
    (implementation : V19AdaptiveRoundCompilation.ByCalls (V19InputSizedVerifier.compactTree I f) G) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction V19UniformSender.interpreter
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) (V19InputSizedVerifier.compactPrograms I f)
      (V19MeasuredBranchSimulator.rounds P G) (SourceSimulator.registerClock front.toReduction G.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := V19InverterValidExecution.commitment I f V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter) ideal
    (V19FairTapeMachine.fairInput hf.outputLength) width hf estimates honest hash codes
  have accuracy := V19MatchedColumnSimulator.measured_of_columns _ G (V19InputSizedVerifier.compact_accuracy I f G implementation)
  exact V19MeasuredArgument.argumentFromCommitment I f V19UniformSender.interpreter width front hf.outputLength
    fast correct hide bind index cost (uniformFamily R) uniformGenerators
    (opening.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      V19UniformSender.interpreter I.wire f efficient) _ _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hidden => V19MeasuredBranchSimulator.guarantee _ G hidden accuracy)

end Workspace
end
end OwfCommit.V19CircuitArgument
