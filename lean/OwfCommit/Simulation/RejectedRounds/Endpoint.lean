import OwfCommit.Arguments.PermutationIndex.Endpoint
import OwfCommit.Simulation.RejectedRounds.Link

/-! It suffices to realize the successful branch on admissible private registers.
    Refused rounds and both phase lists are generated here. -/
namespace OwfCommit.RejectedRoundEndpoint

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
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : RejectedRoundLink.Source)
    (ok : ∀ A, RejectedRoundColumns.Correct protocol (D A)) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (PermutationIndexEndpoint.costs I f hf C W)) verifiers
      (MeasuredBranchSimulator.rounds protocol (RejectedRoundLink.generated I f D))
      (SourceSimulator.registerClock front.toReduction (RejectedRoundLink.generated I f D).clock).time := by
  let G := RejectedRoundLink.generated I f D
  have width := (HonestImplementationWidth.hash_sizes C).2.1
  obtain ⟨fast,correct,hide,bind⟩ :=
    CheckedCommitment.native I f hf (efficient := Efficient)
      (HonestImplementationEndpoint.efficient hf C W) width target emitters
  have transfer := binary_transfer front.toReduction I.wire f opening
  have accuracy := RejectedRoundLink.measured I f D ok
  exact MeasuredArgument.argumentFromCommitment I f sender width front hf.outputLength
    fast correct hide bind (HonestImplementationWidth.hash_sizes C).1
    (PermutationIndexEndpoint.costs I f hf C W) (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      sender I.wire f Efficient) _ _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hidden => MeasuredBranchSimulator.guarantee _ G hidden accuracy)

end

end OwfCommit.RejectedRoundEndpoint
