import V19TargetProofTyped
import V19ResponderProofEndpoint
import V19PadProofEndpoint

/-! An explicit metered hash for the normalized public protocol. The remaining collision interface concerns the measured execution of two linked stages on a supplied classical challenge. No base-hash hardness hypothesis is used. -/
namespace OwfCommit.V19TargetProofEndpoint

open Filter ClassicalInteraction NativeSenderOpening V19TargetProofTyped
open V19LengthProofEndpoint (Instance)
open V19LengthProofSize (Size exists_size)
open V19PadProofNormalize (Secure normalized)
open V19FairTapeMachine (original)
open V19UniformInverter (backend)
open V19UniformCollisionRegistration (Request compileRequest)
open V19ResponderProofMix (Runs)
open V19ResponderProofTrial (assign)
open V19ResponderProofEndpoint (ofRuns)
open V19NativePreparedCommitment (InterpreterTarget)
open V19HonestProofTiming (Efficient Charged)
open V19CheckedCommitment (Emitters)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2600
set_option maxHeartbeats 1400000
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "normFn" => (normalized hf).g
local notation "sender" => V19UniformSender.interpreter

def size : Size (normalized hf).width :=
  Classical.choice (exists_size (normalized hf).secure.outputLength)

def source : Instance :=
  equal (normalized hf).secure (normalized hf).code (size hf)

def publicIndex := V19TargetProofPublic.index (source hf)

def code : V19IndexedWireHash.Code (publicIndex hf) := V19TargetProofCode.code (source hf)

local notation "pub" => publicIndex hf
local notation "protocol" => V19PublicTheorem.protocol (pub).wire normFn
local notation "reflection" => V19SenderReflection.finiteFor pub normFn sender
local notation "constant" => (2*(V19CHVIdealBound.calibration (I := pub) (f := normFn)
  (V19BoundProofEndpoint.bound (I := pub) (f := normFn))).constant)

def compiled := compileRequest pub normFn sender reflection constant

def Responds : Prop :=
  ∀ a : Request sender, Runs pub (compiled hf a) (assign pub)

def target (h : Responds hf) :
    InterpreterTarget (I := pub) (f := normFn) (M := original backend (normalized hf).width)
      sender reflection constant :=
  V19TargetProofTyped.target (normalized hf).secure (normalized hf).code (size hf) (compiled hf)
    (fun a => ofRuns (compile := compiled hf) (A := a) (code hf) (h a))

include hf in
theorem honest : Efficient protocol ∧ PerfectlyCorrect protocol ∧
    ∀ B : SenderSemantics, StatisticallyHiding B.execution protocol :=
  V19PadProofEndpoint.honest pub hf (code hf)

def costs : HonestArgumentCost.LocalCosts protocol :=
  V19PadProofEndpoint.costs pub hf (code hf)

include hf in
theorem charged :
    Charged (V19HonestProofEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code)
      (costs hf) :=
  V19PadProofEndpoint.charged pub hf (code hf)

theorem commitment (h : Responds hf) (emitters : Emitters pub normFn) :
    Efficient protocol ∧ V19TrafficArgument.Commitment pub normFn sender :=
  V19PadProofEndpoint.commitment pub hf (code hf) (target hf h) emitters

end
end OwfCommit.V19TargetProofEndpoint
