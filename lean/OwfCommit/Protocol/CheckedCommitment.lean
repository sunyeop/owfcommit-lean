import OwfCommit.Extraction.SuccessBound.Endpoint
import OwfCommit.Recording.RepairBounds.Endpoint
import OwfCommit.Machines.TapeSimulation.Closure
import OwfCommit.Binding.Reduction.SenderReflection
import OwfCommit.Model.SenderMachine
import OwfCommit.Protocol.Traffic.TrafficArgument

/-! A conditional commitment theorem for the original machine model.
The native CHV lower bound, the finite CMSZ inequalities and the
polynomial clock of the physical random tape are derived here. -/
namespace OwfCommit.CheckedCommitment
open ClassicalInteraction PublicHashKey NativeSenderOpening
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "J" => SenderMachine.interpreter
local notation "reflections" => SenderReflection.finiteFor I f J
local notation "ideal" => ExtractionBoundEndpoint.bound (I := I) (f := f)
local notation "P" => PublicTheorem.protocol I.wire f

/-- This predicate refers to the raw word emitter. The conditional tape
semantics, probability comparisons and width controllers are not its fields. -/
def Emitters : Prop :=
  ∀ (u : SenderMachine.Program) (sign : Bool) (k a : ℕ),
    Nonempty (UniformInverter.Certificate I f J reflections ideal u sign k a)

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop}
  (honest : efficient (PublicTheorem.protocol I.wire f)) (width : HonestArgumentCost.Polynomial F.input)
  (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) (ExtractionBoundEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include width emitters in
def programs (u : SenderMachine.Program) (sign : Bool) (k a : ℕ) :
    InverterValidExecution.AverageCode I f J reflections ideal
      (TapeSimulationClosure.explicit d) u sign k a :=
  TapeSimulationClosure.average width (Classical.choice (emitters u sign k a))

include hf honest width target emitters in
theorem native :
    (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).uniformClassicalP P ∧
      PerfectlyCorrect P ∧
      StatisticallyHiding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution P ∧
      CollapseBinding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution P :=
  InverterValidExecution.commitment I f J reflections ideal
    (TapeSimulationClosure.fair d) width (TapeSimulationClosure.security hf)
    RepairBoundEndpoint.estimates honest (TapeSimulationClosure.includeTarget target)
    (programs I f width emitters)

open private OwfCommit.TrafficArgument.compactOfNative from OwfCommit.Protocol.Traffic.TrafficArgument

include hf honest width target emitters in
theorem commitment : efficient P ∧ TrafficArgument.Commitment I f J := by
  obtain ⟨fast,correct,hide,bind⟩ := native I f hf honest width target emitters
  exact ⟨fast,OwfCommit.TrafficArgument.compactOfNative I f J (efficient := efficient) correct hide bind⟩

end
end OwfCommit.CheckedCommitment
