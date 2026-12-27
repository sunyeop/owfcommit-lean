import OwfCommit.Hashing.TargetReduction.Request
import OwfCommit.Hashing.TargetReduction.Reflection

/-! Only the probabilities of successful observations at the initial state enter the sampler. This interface supports implementations whose invariants hold along reachable executions. -/
namespace OwfCommit.TargetReductionMeasured

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmJoin
open TargetReductionSchedule (Num BitCode)
open PublicHashKey (Index)
open UniformCollisionBackend (Attack)
open UniformCollisionPublic (heavyCode)
open ResponseSamplerFlow (Case size message)
open ResponseSamplerMix (Runs Feed)
open ResponseSamplerTrial (pairWidth)
open ResponseSamplerPacked (coins)
open ResponseSamplerEngine (Engine Faithful run model law live budget)
open ResponseSamplerData (Serves Access)
open ResponseSamplerSeal (closedPlan)
open MeasuredProgramSpec (Specification record)
open MeasuredProgramPlan (Bounded)
open FairTapeMachine (WidthCode)
open NormalizationInput (Input inputs)
open HonestImplementationWidth (polynomial)
open IndexedWireHash (Code)
open NativeSenderOpening (Interpreter)
open UniformCollisionRegistration (Request compileRequest fromSender)
open ResponseSamplerTrial (supplied assign)
open ResponseSamplerWidth (suppliedCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

open TargetReductionRealize (sealed)

section
variable {d w : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {N : ℕ} {p k e : Case w N → ℕ}
    {normal : ∀ i : Case w N, (ProtocolGrid.schedule I.wire f).normal (size i) = true}
    {sign : Case w N → Bool}
    {Q : ∀ i : Case w N, PublicModel.Recorder I f (size i) (normal i) (sign i)}
    (E : ∀ i : Case w N, Engine (Q i) (p i) (k i))
    (hw : ∀ i, (Q i).W = 2^(e i)) (feed : Feed I w)

open TargetReductionRealize (plan kernel challenge)
open MeasuredProgramPlan (probability)

abbrev Exact : Prop :=
  ∀ i b x, ((kernel (Q := Q) hw feed i b) (some x)).toReal =
    probability (plan E hw feed i b) (budget (E i)) (some x) 0

theorem execute (W : WidthCode w) (attack : Attack F)
    (registered : ∀ i, attack (size i) = heavyCode (Q i) (e i) (hw i))
    (H : Exact E hw feed)
    (S : Specification size message (fun i => budget (E i)) (sealed E hw feed)) :
    Runs I attack feed := by
  have built := MeasuredProgramEndpoint.compile S
  apply ResponseSamplerFlow.runs W attack feed built (kernel (Q := Q) hw feed)
  · intro i
    rw [registered i]
    exact law (hw i) (challenge (I := I) feed i)
  · intro i b x
    rw [sealed,ResponseSamplerSeal.mass]
    exact H i b x

end

section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (J : Interpreter)
    (R : ∀ p n, InstrumentReflection.Implementation
      (J.circuit (PublicTheorem.protocol I.wire f) p n))
    (C : ℕ+) (a : Request J)

open TargetReductionRequest (cutoff recorder registered power)

/-- A clocked realization is needed only on the cofinal range of normal lengths.
    Each challenge runs the registered recorder fitted to the same sender. -/
structure Realization where
  N : ℕ
  large : cutoff I f ≤ N
  memory : Case (supplied I) N → ℕ
  width : Case (supplied I) N → ℕ
  engine : ∀ i : Case (supplied I) N,
    Engine (recorder I f J R C a (size i) (large.trans i.property)) (memory i) (width i)
  live : Exact engine (fun i => power I f J R C a (size i) (large.trans i.property)) (assign I)
  meter : Specification size message (fun i => budget (engine i))
    (sealed engine (fun i => power I f J R C a (size i) (large.trans i.property)) (assign I))

theorem runs (B : Code I) (H : Realization I f J R C a) :
    Runs I (compileRequest I f J R C a) (assign I) :=
  execute H.engine
    (fun i => power I f J R C a (size i) (H.large.trans i.property)) (assign I)
    (suppliedCode B) (compileRequest I f J R C a)
    (fun i => registered I f J R C a (size i) (H.large.trans i.property)) H.live H.meter

end

open TargetReductionEndpoint (publicIndex code)
open TargetReductionReflection (Reflection Responds)
open LengthNormalization (Secure normalized)
open UniformCollisionRegistration (Request)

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
end OwfCommit.TargetReductionMeasured
