import OwfCommit.Hashing.TargetReduction.Endpoint

/-! The target reduction works with any fixed realization of the sender circuit. The two-stage execution and target statements use exactly the same realization. -/
namespace OwfCommit.TargetReductionReflection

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
open TargetReductionEndpoint (source publicIndex size code)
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
local notation "pub" => publicIndex hf
local notation "protocol" => PublicTheorem.protocol (pub).wire normFn
local notation "constant" => (2*(CHVIdealBound.calibration (I := pub) (f := normFn)
  (ExtractionBoundEndpoint.bound (I := pub) (f := normFn))).constant)

abbrev Reflection :=
  ∀ p n, InstrumentReflection.Implementation ((sender).circuit protocol p n)

variable (R : Reflection hf)

def compiled := compileRequest pub normFn sender R constant

def Responds : Prop :=
  ∀ a : Request sender, Runs pub (compiled hf R a) (assign pub)

def target (h : Responds hf R) :
    InterpreterTarget (I := pub) (f := normFn) (M := original backend (normalized hf).width)
      sender R constant :=
  TargetReductionTyped.target (normalized hf).secure (normalized hf).code (size hf) (compiled hf R)
    (fun a => ofRuns (compile := compiled hf R) (A := a) (code hf) (h a))

end
end OwfCommit.TargetReductionReflection
