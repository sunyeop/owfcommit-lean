import V19ResponderProofBuilt

/-! Use the same physical sender for the registered response and public target law. -/
namespace OwfCommit.V19ResponderProofResponses

open V19PadProofNormalize (Secure normalized)
open V19TargetProofEndpoint (publicIndex code)
open V19TargetProofReflection (Responds)
open V19TargetProofMeasured (Metered)
open V19ResponderProofPlacement (Available)
open V19EndProofDilation (native)
open V19UniformCollisionRegistration (Request)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1500000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "sender" => V19UniformSender.interpreter
local notation "pub" => publicIndex hf
local notation "normFn" => (normalized hf).g
local notation "constant" => (2*(V19CHVIdealBound.calibration (I := pub) (f := normFn)
  (V19BoundProofEndpoint.bound (I := pub) (f := normFn))).constant)


abbrev Installed : Prop :=
  ∀ a : Request sender, Available pub normFn constant a

theorem metered (H : Installed hf) : Metered hf (native pub normFn) := by
  intro a
  exact V19ResponderProofBuilt.realization (normalized hf).secure
    (code hf) (normalized hf).code (H a)

theorem responds (H : Installed hf) : Responds hf (native pub normFn) :=
  V19TargetProofMeasured.responds hf (native pub normFn) (metered hf H)

def target (H : Installed hf) :=
  V19TargetProofReflection.target hf (native pub normFn) (responds hf H)

end
end OwfCommit.V19ResponderProofResponses

