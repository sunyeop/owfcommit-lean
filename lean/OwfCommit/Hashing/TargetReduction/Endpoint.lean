import OwfCommit.Hashing.TargetReduction.Typed
import OwfCommit.Recording.ResponseSampler.Endpoint
import OwfCommit.OneWayness.Normalization.Endpoint

/-! An explicit metered hash for the normalized public protocol. The remaining collision interface concerns the measured execution of two linked stages on a supplied classical challenge. No base-hash hardness hypothesis is used. -/
namespace OwfCommit.TargetReductionEndpoint

open Filter ClassicalInteraction NativeSenderOpening TargetReductionTyped
open LengthPreservingHashEndpoint (Instance)
open LengthPreservingHashSize (Size exists_size)
open LengthNormalization (Secure normalized)
open FairTapeMachine (original)
open UniformInverter (backend)
open UniformCollisionRegistration (Request compileRequest)
open ResponseSamplerMix (Runs)
open ResponseSamplerTrial (assign)
open ResponseSamplerEndpoint (ofRuns)
open NativePreparedCommitment (InterpreterTarget)
open HonestImplementationTiming (Efficient Charged)
open CheckedCommitment (Emitters)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2600
set_option maxHeartbeats 1400000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "normFn" => (normalized hf).g
local notation "sender" => SenderMachine.interpreter

def size : Size (normalized hf).width :=
  Classical.choice (exists_size (normalized hf).secure.outputLength)

def source : Instance :=
  equal (normalized hf).secure (normalized hf).code (size hf)

def publicIndex := TargetReductionPublic.index (source hf)

def code : IndexedWireHash.Code (publicIndex hf) := TargetReductionCode.code (source hf)

local notation "pub" => publicIndex hf
local notation "protocol" => PublicTheorem.protocol (pub).wire normFn
local notation "reflection" => SenderReflection.finiteFor pub normFn sender
local notation "constant" => (2*(CHVIdealBound.calibration (I := pub) (f := normFn)
  (ExtractionBoundEndpoint.bound (I := pub) (f := normFn))).constant)

def compiled := compileRequest pub normFn sender reflection constant

def Responds : Prop :=
  ∀ a : Request sender, Runs pub (compiled hf a) (assign pub)

def target (h : Responds hf) :
    InterpreterTarget (I := pub) (f := normFn) (M := original backend (normalized hf).width)
      sender reflection constant :=
  TargetReductionTyped.target (normalized hf).secure (normalized hf).code (size hf) (compiled hf)
    (fun a => ofRuns (compile := compiled hf) (A := a) (code hf) (h a))

include hf in
theorem honest : Efficient protocol ∧ PerfectlyCorrect protocol ∧
    ∀ B : SenderSemantics, StatisticallyHiding B.execution protocol :=
  NormalizationEndpoint.honest pub hf (code hf)

def costs : HonestArgumentCost.LocalCosts protocol :=
  NormalizationEndpoint.costs pub hf (code hf)

include hf in
theorem charged :
    Charged (HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code)
      (costs hf) :=
  NormalizationEndpoint.charged pub hf (code hf)

theorem commitment (h : Responds hf) (emitters : Emitters pub normFn) :
    Efficient protocol ∧ TrafficArgument.Commitment pub normFn sender :=
  NormalizationEndpoint.commitment pub hf (code hf) (target hf h) emitters

end
end OwfCommit.TargetReductionEndpoint
