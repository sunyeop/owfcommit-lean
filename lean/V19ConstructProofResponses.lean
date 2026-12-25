import V19ConstructProofEndpoint
import V19ResponderProofResponses
import V19RecordProofFull

/-! All registered response programs for the public index and the physical sender have uniform implementations. -/
namespace OwfCommit.V19ConstructProofResponses

open ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19BridgeProofAvailable
open V19HonestProofTiming (Efficient)
open V19RoutineProofGrowth (Poly)
open V19TargetProofEndpoint (publicIndex code costs)
open V19TargetProofReflection (Responds target)
open V19PadProofNormalize (Secure normalized)
open V19EndProofDilation (native)
open V19InverterValidExecution (AverageCode)
open V19ResponderProofResponses (Installed)
open V19ConstructProofEndpoint (Responses)
open V19TargetProofMeasured (Metered)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "F₀" => V19TargetProofPublic.base (V19TargetProofEndpoint.source hf)
local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "R₀" => native I₀ g₀
local notation "J₀" => V19UniformSender.interpreter
local notation "P₀" => V19PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => V19InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => V19RejectProofLink.generated I₀ g₀
  (V19CoherentProofCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "ideal₀" => V19BoundProofEndpoint.bound (I := I₀) (f := g₀)

theorem installed : Installed hf :=
  fun a => V19RecordProofFull.physical I₀ g₀ (2*(V19CHVIdealBound.calibration ideal₀).constant)
    a (normalized hf).secure (code hf) (normalized hf).code

theorem metered : Metered hf R₀ := V19ResponderProofResponses.metered hf (installed hf)

theorem responses : Responses hf := V19ResponderProofResponses.responds hf (installed hf)

end

end OwfCommit.V19ConstructProofResponses
