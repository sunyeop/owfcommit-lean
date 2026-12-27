import OwfCommit.Hashing.TargetReduction.Request
import OwfCommit.Hashing.TargetReduction.Reflection

/-! A uniform measured implementation for each registered request supplies the target property used by the public protocol. -/
namespace OwfCommit.TargetReductionMetered

open NativeSenderOpening
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2600
set_option maxHeartbeats 1600000
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule
open TargetReductionEndpoint (publicIndex code)
open TargetReductionReflection (Reflection Responds)
open LengthNormalization (Secure normalized)
open UniformCollisionRegistration (Request)
open TargetReductionRequest (Realization runs)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
    (R : Reflection hf)

local notation "sender" => SenderMachine.interpreter
local notation "pub" => publicIndex hf
local notation "normFn" => (normalized hf).g
local notation "constant" => (2*(CHVIdealBound.calibration (I := pub) (f := normFn)
  (ExtractionBoundEndpoint.bound (I := pub) (f := normFn))).constant)

abbrev Metered :=
  ∀ a : Request sender, Nonempty (Realization pub normFn sender R constant a)

theorem responds (H : Metered hf R) : Responds hf R := by
  intro a
  exact runs pub normFn sender R constant a (code hf) (Classical.choice (H a))

def target (H : Metered hf R) :=
  TargetReductionReflection.target hf R (responds hf R H)

end
end OwfCommit.TargetReductionMetered
