import OwfCommit.Protocol.CheckedCommitment
import OwfCommit.Protocol.HonestImplementation.Timing
import OwfCommit.Protocol.HonestImplementation.Width

/-!
# Honest execution of the public commitment

From the one-way family, the public hash implementation and the output-width program,
construct all four honest operations and bound the sizes of the inputs on live
histories.
-/
namespace OwfCommit.HonestImplementationEndpoint

open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open HonestImplementationScale (LiveScale)
open HonestImplementationTiming (Protocol Efficient)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "P" => PublicTheorem.protocol I.wire f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

include hf C W in
/-- Choose a classical implementation whose bounds cover every history admitted by the
stopping rule. -/
theorem live : ∃ E : Protocol P, LiveScale (ExchangeGrammar.rule I.wire f) E.scale := by
  obtain ⟨D,L⟩ := HonestImplementationScale.bounded hf C W
  exact ⟨⟨HonestImplementationMachines.implementation hf C W,D⟩,L⟩

include hf C W in
def machine : Protocol P := (live hf C W).choose

include hf C W in
/-- The constructed bit protocol has efficient honest parties. -/
theorem efficient : Efficient P := ⟨machine hf C W⟩

variable (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) (ExtractionBoundEndpoint.bound (I := I) (f := f))).constant))
  (emitters : CheckedCommitment.Emitters I f)

include hf C W target emitters in
/-- Combine honest execution with the target-hash reduction and the programs emitting the
inverter circuits to obtain security for the compact transcript. -/
theorem commitment : Efficient P ∧ TrafficArgument.Commitment I f SenderMachine.interpreter :=
  CheckedCommitment.commitment I f hf (efficient := Efficient) (efficient hf C W)
    (HonestImplementationWidth.hash_sizes C).2.1 target emitters

end

end OwfCommit.HonestImplementationEndpoint
