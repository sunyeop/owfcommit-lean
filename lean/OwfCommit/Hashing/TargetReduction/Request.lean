import OwfCommit.Hashing.TargetReduction.Realize
import OwfCommit.Recording.ResponseSampler.Width
import OwfCommit.Binding.Reduction.UniformCollisionRegistration

/-! Beyond the registration cutoff the concrete sender request runs exactly the scheduled recorder, with the same reflection and dyadic slot range. -/
namespace OwfCommit.TargetReductionRequest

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
open TargetReductionRealize (sealed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2600
set_option maxHeartbeats 1600000
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule
open private OwfCommit.FiniteGateCompiler.normal OwfCommit.FiniteGateCompiler.exponent
  OwfCommit.FiniteGateCompiler.regular from OwfCommit.Circuits.Gates.FiniteGateCompiler

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (J : Interpreter)
    (R : ∀ p n, InstrumentReflection.Implementation
      (J.circuit (PublicTheorem.protocol I.wire f) p n))
    (C : ℕ+) (a : Request J)

abbrev cutoff := (OwfCommit.FiniteGateCompiler.regular (I := I) (f := f)).choose

abbrev normal (n : ℕ) (h : cutoff I f ≤ n) :=
  OwfCommit.FiniteGateCompiler.normal (I := I) (f := f) n h

abbrev exponent (n : ℕ) :=
  OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) n a.bindingExponent

abbrev settings (n : ℕ) (h : cutoff I f ≤ n) :=
  PhysicalSender.parameters I f n (normal I f n h) a.orientation a.bindingExponent
    (J.circuit (PublicTheorem.protocol I.wire f) a.sender n) (R a.sender n)

abbrev native (n : ℕ) (h : cutoff I f ≤ n) :=
  let b := MeasuredCHVFamily.width d a.extractionExponent (fun _ => C) n
  (((settings I f J R a n h).setup b).input b).native

abbrev recorder (n : ℕ) (h : cutoff I f ≤ n) :=
  (native I f J R C a n h).recorder

theorem power (n : ℕ) (h : cutoff I f ≤ n) :
    (recorder I f J R C a n h).W = 2^(exponent I f J a n) :=
  (native I f J R C a n h).scheduled.1

theorem registered (n : ℕ) (h : cutoff I f ≤ n) :
    compileRequest I f J R C a n =
      heavyCode (recorder I f J R C a n h) (exponent I f J a n) (power I f J R C a n h) :=
  UniformCollisionBackend.eventual_at F (cutoff I f) n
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
  TargetReductionRealize.runs H.engine
    (fun i => power I f J R C a (size i) (H.large.trans i.property)) (assign I)
    (suppliedCode B) (compileRequest I f J R C a)
    (fun i => registered I f J R C a (size i) (H.large.trans i.property)) H.faithful H.meter

end
end OwfCommit.TargetReductionRequest
