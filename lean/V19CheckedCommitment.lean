import V19BoundProofEndpoint
import V19RepairProofEndpoint
import V19TapeProofClosure
import V19SenderReflection
import V19UniformSender
import V19TrafficArgument

/-! A conditional commitment theorem for the original machine model.
The native CHV lower bound, the finite CMSZ inequalities and the
polynomial clock of the physical random tape are derived here. -/
namespace OwfCommit.V19CheckedCommitment
open ClassicalInteraction V19PublicKey NativeSenderOpening
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "J" => V19UniformSender.interpreter
local notation "reflections" => V19SenderReflection.finiteFor I f J
local notation "ideal" => V19BoundProofEndpoint.bound (I := I) (f := f)
local notation "P" => V19PublicTheorem.protocol I.wire f

/-- This predicate refers to the raw word emitter. The conditional tape
semantics, probability comparisons and width controllers are not its fields. -/
def Emitters : Prop :=
  ∀ (u : V19UniformSender.Program) (sign : Bool) (k a : ℕ),
    Nonempty (V19UniformInverter.Certificate I f J reflections ideal u sign k a)

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop}
  (honest : efficient (V19PublicTheorem.protocol I.wire f)) (width : HonestArgumentCost.Polynomial F.input)
  (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) (V19BoundProofEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include width emitters in
def programs (u : V19UniformSender.Program) (sign : Bool) (k a : ℕ) :
    V19InverterValidExecution.AverageCode I f J reflections ideal
      (V19TapeProofClosure.explicit d) u sign k a :=
  V19TapeProofClosure.average width (Classical.choice (emitters u sign k a))

include hf honest width target emitters in
theorem native :
    (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).uniformClassicalP P ∧
      PerfectlyCorrect P ∧
      StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution P ∧
      CollapseBinding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution P :=
  V19InverterValidExecution.commitment I f J reflections ideal
    (V19TapeProofClosure.fair d) width (V19TapeProofClosure.security hf)
    V19RepairProofEndpoint.estimates honest (V19TapeProofClosure.includeTarget target)
    (programs I f width emitters)

open private OwfCommit.V19TrafficArgument.compactOfNative from V19TrafficArgument

include hf honest width target emitters in
theorem commitment : efficient P ∧ V19TrafficArgument.Commitment I f J := by
  obtain ⟨fast,correct,hide,bind⟩ := native I f hf honest width target emitters
  exact ⟨fast,OwfCommit.V19TrafficArgument.compactOfNative I f J (efficient := efficient) correct hide bind⟩

end
end OwfCommit.V19CheckedCommitment
