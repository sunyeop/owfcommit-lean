import OwfCommit.Simulation.Coherent.Core
import OwfCommit.Simulation.RejectedRounds.Endpoint

/-! A finite simulator compiled from the public protocols and verifier programs. Only commitment security and the opening reduction remain as additional premises. -/
namespace OwfCommit.CoherentSimulationEndpoint

open Filter ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open OpeningFramingHardware CheckedCommitment
open scoped Matrix.Norms.L2Operator
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HonestImplementationTiming (Efficient Charged)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "sender" => SenderMachine.interpreter
local notation "protocol" => PublicTheorem.protocol I.wire f
local notation "verifiers" => InputSizedVerifier.compactPrograms I f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

local notation "codec" => TrafficCalendar.codec I.wire f
local notation "G" => RejectedRoundLink.generated I f (CoherentSimulationCore.source hf C W)
local notation "sim" => MeasuredBranchSimulator.rounds protocol G

/-- Simulation uses only the public hash evaluator. In particular its proof is
independent of collision security, of the CHV approximation, and of soundness. -/
theorem simulator {R} (front : DirectedHamiltonian.BinaryCompiler R) :
    SourceSimulator.SecureWith (R := R)
      (TrafficArgument.views I f front.toReduction verifiers sim) protocol id ∧
    SourceSimulator.Polynomial id (SourceSimulator.registerClock front.toReduction (G).clock).time := by
  let sem := NativePreparedCommitment.semantics (I := I) (f := f) sender Efficient
  have hide := PublicHiding.statisticallyHiding sem I.wire f
  have law := MeasuredBranchSimulator.guarantee protocol G hide
    (CoherentSimulationCore.measured hf C W)
  exact ⟨CompactVerifier.approxSecureWith codec (TrafficArgument.incoming I f) verifiers
    (B := sem) front.toReduction _ sim hide law,(G).sourceClock_polynomial front.toReduction⟩

variable (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) (ExtractionBoundEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf C W target emitters in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : ∀ (A : SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧
        Nonempty (Calls (UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1)))) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (PermutationIndexEndpoint.costs I f hf C W)) verifiers
      (MeasuredBranchSimulator.rounds protocol (RejectedRoundLink.generated I f (CoherentSimulationCore.source hf C W)))
      (SourceSimulator.registerClock front.toReduction (RejectedRoundLink.generated I f (CoherentSimulationCore.source hf C W)).clock).time :=
  RejectedRoundEndpoint.argument I f hf C W target emitters front opening _
    (CoherentSimulationCore.correct hf C W)

end

end OwfCommit.CoherentSimulationEndpoint
