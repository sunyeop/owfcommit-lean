import OwfCommit.Arguments.Implementation.Available
import OwfCommit.Simulation.Coherent.Endpoint

/-! The measured simulator and the finite graph-call compiler share the
public protocol. The two remaining opening premises refer to independent
typed code on the first and last calls. -/
namespace OwfCommit.ArgumentImplementationEndpoint

open ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open CheckedCommitment ArgumentImplementationAvailable
open scoped Matrix.Norms.L2Operator
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HonestImplementationTiming (Efficient)
open WordAlgorithmGrowth (Poly)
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

local notation "G" => RejectedRoundLink.generated I f (CoherentSimulationCore.source hf C W)

variable (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) (ExtractionBoundEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf C W target emitters in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (first : ∀ A, Begins front.toReduction I.wire f A)
    (last : ∀ A t, Closes front.toReduction I.wire f A t) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (PermutationIndexEndpoint.costs I f hf C W)) verifiers
      (MeasuredBranchSimulator.rounds protocol G)
      (SourceSimulator.registerClock front.toReduction (G).clock).time := by
  have index : Poly id I.length := (HonestImplementationWidth.hash_sizes C).1
  have hash : Poly id F.input := (HonestImplementationWidth.hash_sizes C).2.1
  obtain ⟨fast,correct,hide,bind⟩ :=
    CheckedCommitment.native I f hf (efficient := Efficient)
      (HonestImplementationEndpoint.efficient hf C W) hash target emitters
  have transfer := reduction front.toReduction I.wire f (index.add hash) hash
    (HonestImplementationWidth.polynomial W) first last
  exact MeasuredArgument.argumentFromCommitment I f sender hash front hf.outputLength
    fast correct hide bind index (PermutationIndexEndpoint.costs I f hf C W)
    (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      sender I.wire f Efficient) _ _ _ _ ((G).sourceClock_polynomial front.toReduction)
    (fun hidden => MeasuredBranchSimulator.guarantee _ G hidden (CoherentSimulationCore.measured hf C W))

end
end OwfCommit.ArgumentImplementationEndpoint
