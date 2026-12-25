import V19TargetProofRequest
import V19TargetProofReflection

/-! A uniform measured implementation for each registered request supplies the target property used by the public protocol. -/
namespace OwfCommit.V19TargetProofMetered

open NativeSenderOpening
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2600
set_option maxHeartbeats 1600000
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule
open V19TargetProofEndpoint (publicIndex code)
open V19TargetProofReflection (Reflection Responds)
open V19PadProofNormalize (Secure normalized)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (Realization runs)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
    (R : Reflection hf)

local notation "sender" => V19UniformSender.interpreter
local notation "pub" => publicIndex hf
local notation "normFn" => (normalized hf).g
local notation "constant" => (2*(V19CHVIdealBound.calibration (I := pub) (f := normFn)
  (V19BoundProofEndpoint.bound (I := pub) (f := normFn))).constant)

abbrev Metered :=
  ∀ a : Request sender, Nonempty (Realization pub normFn sender R constant a)

theorem responds (H : Metered hf R) : Responds hf R := by
  intro a
  exact runs pub normFn sender R constant a (code hf) (Classical.choice (H a))

def target (H : Metered hf R) :=
  V19TargetProofReflection.target hf R (responds hf R H)

end
end OwfCommit.V19TargetProofMetered
