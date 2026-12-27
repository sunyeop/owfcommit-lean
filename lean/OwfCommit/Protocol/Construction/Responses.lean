import OwfCommit.Protocol.Construction.Endpoint
import OwfCommit.Recording.ResponseSampler.Responses
import OwfCommit.Recording.Controller.Full

/-!
# Uniform implementations of the distinguishing responses

Generate the physical programs at the same public index and calibration used by the
binding argument.
-/
namespace OwfCommit.ProtocolConstructionResponses

open ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open ArgumentImplementationAvailable
open HonestImplementationTiming (Efficient)
open WordAlgorithmGrowth (Poly)
open TargetReductionEndpoint (publicIndex code costs)
open TargetReductionReflection (Responds target)
open LengthNormalization (Secure normalized)
open SenderMemoryDilation (native)
open InverterValidExecution (AverageCode)
open ResponseSamplerResponses (Installed)
open ProtocolConstructionEndpoint (Responses)
open TargetReductionMeasured (Metered)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "F₀" => TargetReductionPublic.base (TargetReductionEndpoint.source hf)
local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "R₀" => native I₀ g₀
local notation "J₀" => SenderMachine.interpreter
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "ideal₀" => ExtractionBoundEndpoint.bound (I := I₀) (f := g₀)

/-- Realize every registered response operation by a physical program for the normalized
one-way family. -/
theorem installed : Installed hf :=
  fun a => RecorderControllerFull.physical I₀ g₀ (2*(CHVIdealBound.calibration ideal₀).constant)
    a (normalized hf).secure (code hf) (normalized hf).code

/-- Obtain the time bounds for these programs from their physical implementation. -/
theorem metered : Metered hf R₀ := ResponseSamplerResponses.metered hf (installed hf)

/-- Use the registered implementation in the response comparisons for the constructed
protocol. -/
theorem responses : Responses hf := ResponseSamplerResponses.responds hf (installed hf)

end

end OwfCommit.ProtocolConstructionResponses
