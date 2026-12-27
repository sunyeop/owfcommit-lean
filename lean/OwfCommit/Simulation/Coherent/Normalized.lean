import OwfCommit.Simulation.Coherent.Endpoint
import OwfCommit.OneWayness.Normalization.Endpoint

/-! The normalized OWF already supplies its output width. Both the simulator and the execution clock are explicit. -/
namespace OwfCommit.CoherentSimulationNormalized

open Filter ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open OpeningFramingHardware CheckedCommitment
open scoped Matrix.Norms.L2Operator
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HonestImplementationTiming (Efficient Charged)
open LengthNormalization (Secure normalized)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} (I : Index F)
  (hf : Secure f) (C : Code I)

local notation "normFn" => (normalized hf).g
local notation "sender" => SenderMachine.interpreter
local notation "protocol" => PublicTheorem.protocol I.wire normFn
local notation "verifiers" => InputSizedVerifier.compactPrograms I normFn
local notation "gen" => RejectedRoundLink.generated I normFn
  (CoherentSimulationCore.source (normalized hf).secure C (normalized hf).code)

theorem simulator {R} (front : DirectedHamiltonian.BinaryCompiler R) :
    SourceSimulator.SecureWith (R := R)
      (TrafficArgument.views I normFn front.toReduction verifiers
        (MeasuredBranchSimulator.rounds protocol gen)) protocol id ∧
    SourceSimulator.Polynomial id (SourceSimulator.registerClock front.toReduction (gen).clock).time :=
  CoherentSimulationEndpoint.simulator I normFn (normalized hf).secure C (normalized hf).code front

include hf C in
theorem argument
    (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := normFn)
    (M := FairTapeMachine.original UniformInverter.backend (normalized hf).width) SenderMachine.interpreter
    (SenderReflection.finiteFor I normFn SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := normFn) (ExtractionBoundEndpoint.bound (I := I) (f := normFn))).constant))
  (emitters : Emitters I normFn) {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : ∀ (A : SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧
        Nonempty (Calls (UniformOpeningReduction.binarySource front.toReduction I.wire normFn A m)
          ((sender).circuit protocol u m) protocol m (UniformPublicStop.live I.wire normFn protocol m)
          (inversePower m loss) (inversePower m (loss+t+1)))) :
    TrafficArgument.Conclusion (I := I) (f := normFn) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (NormalizationEndpoint.costs I hf C)) verifiers
      (MeasuredBranchSimulator.rounds protocol (gen))
      (SourceSimulator.registerClock front.toReduction (gen).clock).time :=
  CoherentSimulationEndpoint.argument I normFn (normalized hf).secure C (normalized hf).code
    target emitters front opening

end

end OwfCommit.CoherentSimulationNormalized
