import V19TargetProofRealize
import V19ResponderProofWidth
import V19UniformCollisionRegistration

/-! Beyond the registration cutoff the concrete sender request runs exactly the scheduled recorder, with the same reflection and dyadic slot range. -/
namespace OwfCommit.V19TargetProofRequest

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
open V19TargetProofRealize (sealed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2600
set_option maxHeartbeats 1600000
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule
open private OwfCommit.V19FiniteGateCompiler.normal OwfCommit.V19FiniteGateCompiler.exponent
  OwfCommit.V19FiniteGateCompiler.regular from V19FiniteGateCompiler

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (J : Interpreter)
    (R : ∀ p n, V19InstrumentReflection.Implementation
      (J.circuit (V19PublicTheorem.protocol I.wire f) p n))
    (C : ℕ+) (a : Request J)

abbrev cutoff := (OwfCommit.V19FiniteGateCompiler.regular (I := I) (f := f)).choose

abbrev normal (n : ℕ) (h : cutoff I f ≤ n) :=
  OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f) n h

abbrev exponent (n : ℕ) :=
  OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) n a.bindingExponent

abbrev settings (n : ℕ) (h : cutoff I f ≤ n) :=
  V19PhysicalSender.parameters I f n (normal I f n h) a.orientation a.bindingExponent
    (J.circuit (V19PublicTheorem.protocol I.wire f) a.sender n) (R a.sender n)

abbrev native (n : ℕ) (h : cutoff I f ≤ n) :=
  let b := V19MeasuredCHVFamily.width d a.extractionExponent (fun _ => C) n
  (((settings I f J R a n h).setup b).input b).native

abbrev recorder (n : ℕ) (h : cutoff I f ≤ n) :=
  (native I f J R C a n h).recorder

theorem power (n : ℕ) (h : cutoff I f ≤ n) :
    (recorder I f J R C a n h).W = 2^(exponent I f J a n) :=
  (native I f J R C a n h).scheduled.1

theorem registered (n : ℕ) (h : cutoff I f ≤ n) :
    compileRequest I f J R C a n =
      heavyCode (recorder I f J R C a n h) (exponent I f J a n) (power I f J R C a n h) :=
  V19UniformCollisionBackend.eventual_at F (cutoff I f) n
    (fun m hm => heavyCode (recorder I f J R C a m hm) (exponent I f J a m)
      (power I f J R C a m hm)) h

/-- A clocked realization is needed only on the cofinal range of normal lengths.
    Each challenge runs the registered recorder fitted to the same sender. -/
structure Realization where
  N : ℕ
  large : cutoff I f ≤ N
  memory : Case (supplied I) N → ℕ
  width : Case (supplied I) N → ℕ
  engine : ∀ i : Case (supplied I) N,
    Engine (recorder I f J R C a (size i) (large.trans i.property)) (memory i) (width i)
  faithful : ∀ i, Faithful (engine i)
  meter : Specification size message (fun i => budget (engine i))
    (sealed engine (fun i => power I f J R C a (size i) (large.trans i.property)) (assign I))

theorem runs (B : Code I) (H : Realization I f J R C a) :
    Runs I (compileRequest I f J R C a) (assign I) :=
  V19TargetProofRealize.runs H.engine
    (fun i => power I f J R C a (size i) (H.large.trans i.property)) (assign I)
    (suppliedCode B) (compileRequest I f J R C a)
    (fun i => registered I f J R C a (size i) (H.large.trans i.property)) H.faithful H.meter

end
end OwfCommit.V19TargetProofRequest
