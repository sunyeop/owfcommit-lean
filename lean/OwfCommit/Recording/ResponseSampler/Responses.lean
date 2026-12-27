import OwfCommit.Recording.ResponseSampler.Built

/-! Use the same physical sender for the registered response and public target law. -/
namespace OwfCommit.ResponseSamplerResponses

open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (publicIndex code)
open TargetReductionReflection (Responds)
open TargetReductionMeasured (Metered)
open ResponseSamplerPlacement (Available)
open SenderMemoryDilation (native)
open UniformCollisionRegistration (Request)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1500000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "sender" => SenderMachine.interpreter
local notation "pub" => publicIndex hf
local notation "normFn" => (normalized hf).g
local notation "constant" => (2*(CHVIdealBound.calibration (I := pub) (f := normFn)
  (ExtractionBoundEndpoint.bound (I := pub) (f := normFn))).constant)


abbrev Installed : Prop :=
  ∀ a : Request sender, Available pub normFn constant a

theorem metered (H : Installed hf) : Metered hf (native pub normFn) := by
  intro a
  exact ResponseSamplerBuilt.realization (normalized hf).secure
    (code hf) (normalized hf).code (H a)

theorem responds (H : Installed hf) : Responds hf (native pub normFn) :=
  TargetReductionMeasured.responds hf (native pub normFn) (metered hf H)

def target (H : Installed hf) :=
  TargetReductionReflection.target hf (native pub normFn) (responds hf H)

end
end OwfCommit.ResponseSamplerResponses
