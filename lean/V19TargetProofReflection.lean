import V19TargetProofEndpoint

/-! The target reduction works with any fixed realization of the sender circuit. The two-stage execution and target statements use exactly the same realization. -/
namespace OwfCommit.V19TargetProofReflection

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
open V19TargetProofEndpoint (source publicIndex size code)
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
local notation "pub" => publicIndex hf
local notation "protocol" => V19PublicTheorem.protocol (pub).wire normFn
local notation "constant" => (2*(V19CHVIdealBound.calibration (I := pub) (f := normFn)
  (V19BoundProofEndpoint.bound (I := pub) (f := normFn))).constant)

abbrev Reflection :=
  ∀ p n, V19InstrumentReflection.Implementation ((sender).circuit protocol p n)

variable (R : Reflection hf)

def compiled := compileRequest pub normFn sender R constant

def Responds : Prop :=
  ∀ a : Request sender, Runs pub (compiled hf R a) (assign pub)

def target (h : Responds hf R) :
    InterpreterTarget (I := pub) (f := normFn) (M := original backend (normalized hf).width)
      sender R constant :=
  V19TargetProofTyped.target (normalized hf).secure (normalized hf).code (size hf) (compiled hf R)
    (fun a => ofRuns (compile := compiled hf R) (A := a) (code hf) (h a))

end
end OwfCommit.V19TargetProofReflection
