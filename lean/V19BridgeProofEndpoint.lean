import V19BridgeProofAvailable
import V19CoherentProofEndpoint

/-! The measured simulator and the finite graph-call compiler share the
public protocol. The two remaining opening premises refer to independent
typed code on the first and last calls. -/
namespace OwfCommit.V19BridgeProofEndpoint

open ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19CheckedCommitment V19BridgeProofAvailable
open scoped Matrix.Norms.L2Operator
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19HonestProofTiming (Efficient)
open V19RoutineProofGrowth (Poly)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "sender" => V19UniformSender.interpreter
local notation "protocol" => V19PublicTheorem.protocol I.wire f
local notation "verifiers" => V19InputSizedVerifier.compactPrograms I f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

local notation "G" => V19RejectProofLink.generated I f (V19CoherentProofCore.source hf C W)

variable (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) (V19BoundProofEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf C W target emitters in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (first : ∀ A, Begins front.toReduction I.wire f A)
    (last : ∀ A t, Closes front.toReduction I.wire f A t) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (V19RankProofEndpoint.costs I f hf C W)) verifiers
      (V19MeasuredBranchSimulator.rounds protocol G)
      (SourceSimulator.registerClock front.toReduction (G).clock).time := by
  have index : Poly id I.length := (V19HonestProofWidth.hash_sizes C).1
  have hash : Poly id F.input := (V19HonestProofWidth.hash_sizes C).2.1
  obtain ⟨fast,correct,hide,bind⟩ :=
    V19CheckedCommitment.native I f hf (efficient := Efficient)
      (V19HonestProofEndpoint.efficient hf C W) hash target emitters
  have transfer := reduction front.toReduction I.wire f (index.add hash) hash
    (V19HonestProofWidth.polynomial W) first last
  exact V19MeasuredArgument.argumentFromCommitment I f sender hash front hf.outputLength
    fast correct hide bind index (V19RankProofEndpoint.costs I f hf C W)
    (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      sender I.wire f Efficient) _ _ _ _ ((G).sourceClock_polynomial front.toReduction)
    (fun hidden => V19MeasuredBranchSimulator.guarantee _ G hidden (V19CoherentProofCore.measured hf C W))

end
end OwfCommit.V19BridgeProofEndpoint
