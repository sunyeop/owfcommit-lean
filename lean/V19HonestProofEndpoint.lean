import V19CheckedCommitment
import V19HonestProofTiming
import V19HonestProofWidth

/-! Derive the honest implementation and polynomial hash width before applying the conditional commitment theorem. -/
namespace OwfCommit.V19HonestProofEndpoint

open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
open V19HonestProofScale (LiveScale)
open V19HonestProofTiming (Protocol Efficient)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "P" => V19PublicTheorem.protocol I.wire f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

include hf C W in
theorem live : ∃ E : Protocol P, LiveScale (V19Abort.rule I.wire f) E.scale := by
  obtain ⟨D,L⟩ := V19HonestProofScale.bounded hf C W
  exact ⟨⟨V19HonestProofMachines.implementation hf C W,D⟩,L⟩

include hf C W in
def machine : Protocol P := (live hf C W).choose

include hf C W in
theorem efficient : Efficient P := ⟨machine hf C W⟩

variable (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) (V19BoundProofEndpoint.bound (I := I) (f := f))).constant))
  (emitters : V19CheckedCommitment.Emitters I f)

include hf C W target emitters in
theorem commitment : Efficient P ∧ V19TrafficArgument.Commitment I f V19UniformSender.interpreter :=
  V19CheckedCommitment.commitment I f hf (efficient := Efficient) (efficient hf C W)
    (V19HonestProofWidth.hash_sizes C).2.1 target emitters

end

end OwfCommit.V19HonestProofEndpoint
