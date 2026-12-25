import V19TargetProofRequest
import V19TargetProofReflection

/-! Only the probabilities of successful observations at the initial state enter the sampler. This interface supports implementations whose invariants hold along reachable executions. -/
namespace OwfCommit.V19TargetProofMeasured

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofJoin
open V19TargetProofSchedule (Num BitCode)
open V19PublicKey (Index)
open V19UniformCollisionBackend (Attack)
open V19UniformCollisionPublic (heavyCode)
open V19ResponderProofFlow (Case size message)
open V19ResponderProofMix (Runs Feed)
open V19ResponderProofTrial (pairWidth)
open V19ResponderProofPacked (coins)
open V19ResponderProofEngine (Engine Faithful run model law live budget)
open V19ResponderProofData (Serves Access)
open V19ResponderProofSeal (closedPlan)
open V19FlowProofSpec (Specification record)
open V19FlowProofPlan (Bounded)
open V19FairTapeMachine (WidthCode)
open V19PadProofInput (Input inputs)
open V19HonestProofWidth (polynomial)
open V19IndexedWireHash (Code)
open NativeSenderOpening (Interpreter)
open V19UniformCollisionRegistration (Request compileRequest fromSender)
open V19ResponderProofTrial (supplied assign)
open V19ResponderProofWidth (suppliedCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

open V19TargetProofRealize (sealed)

section
variable {d w : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {N : ℕ} {p k e : Case w N → ℕ}
    {normal : ∀ i : Case w N, (V19Grid.schedule I.wire f).normal (size i) = true}
    {sign : Case w N → Bool}
    {Q : ∀ i : Case w N, V19PublicModel.Recorder I f (size i) (normal i) (sign i)}
    (E : ∀ i : Case w N, Engine (Q i) (p i) (k i))
    (hw : ∀ i, (Q i).W = 2^(e i)) (feed : Feed I w)

open V19TargetProofRealize (plan kernel challenge)
open V19FlowProofPlan (probability)

abbrev Exact : Prop :=
  ∀ i b x, ((kernel (Q := Q) hw feed i b) (some x)).toReal =
    probability (plan E hw feed i b) (budget (E i)) (some x) 0

theorem execute (W : WidthCode w) (attack : Attack F)
    (registered : ∀ i, attack (size i) = heavyCode (Q i) (e i) (hw i))
    (H : Exact E hw feed)
    (S : Specification size message (fun i => budget (E i)) (sealed E hw feed)) :
    Runs I attack feed := by
  have built := V19FlowProofEndpoint.compile S
  apply V19ResponderProofFlow.runs W attack feed built (kernel (Q := Q) hw feed)
  · intro i
    rw [registered i]
    exact law (hw i) (challenge (I := I) feed i)
  · intro i b x
    rw [sealed,V19ResponderProofSeal.mass]
    exact H i b x

end

section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (J : Interpreter)
    (R : ∀ p n, V19InstrumentReflection.Implementation
      (J.circuit (V19PublicTheorem.protocol I.wire f) p n))
    (C : ℕ+) (a : Request J)

open V19TargetProofRequest (cutoff recorder registered power)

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

open V19TargetProofEndpoint (publicIndex code)
open V19TargetProofReflection (Reflection Responds)
open V19PadProofNormalize (Secure normalized)
open V19UniformCollisionRegistration (Request)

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
end OwfCommit.V19TargetProofMeasured
