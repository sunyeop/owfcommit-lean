import OwfCommit.Recording.Construction.Generate
import OwfCommit.Recording.Construction.Uniform
import OwfCommit.Extraction.Tags.Target

/-! Add the physical initialization and the public seed to the per-tag routine, and recover the observed success probability at each copy. -/
namespace OwfCommit.RecorderConstructionDevice

open ClassicalInteraction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open SenderMachine (interpreter)
open UniformCollisionRegistration (Request)
open TargetReductionRequest (cutoff)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerRoutines (source memory embedding)
open RecorderConstructionInput (Case)
open SenderMemoryDilation (native)
open RecorderConstructionCode (reported)
open RecorderControllerSetup (rel)
open RecorderControllerNative (slice)
open CHVPrefixExecution (Schedule Queries Pick Coord)
open TreeSourceExtraction (pivots)
open RecorderConstructionPipeline (seed tag)
open RecorderConstructionDraw (Mixtures)
open EffectBound (precision precision_pos runQueries)
open InverterInstrument (challenge atTag)
open CHVJointOracle (labels)
open PooledInverterInstrument (Component Repetition)
open ControllerBoundDomain (onesInput)
open scoped Classical
open PublicTheorem (protocol)
open FairTapeMachine (WidthCode)
open LengthNormalization (Secure)
open ResponseSamplerPlacement (Installation)
open ResponseSamplerResolve (device)
open ResponseSamplerMachine (span)
open RecorderConstructionModel (bits system depth calls)
open RecorderConstructionSizes (Limits Space regular prior queried)
open PrefixCircuitInstall (plan duration cost)
open RecorderConstructionReach (tracks)
open RecorderConstructionSupport (Output)
open RecorderConstructionPrefix (readPrefix)
open ResponseSamplerLink (Live)
open ResponseSamplerSubset (Tracks)
open MeasuredProgramPlan (Plan Bounded)
open CHVPrefixExecution (Tape target)
open TreeSourceExtraction (labelWidth)
open HonestSuffixCode (point Point)
open MarkedDecomposition (componentCopies)
open SelectedSourceIH (copyStart)

open StackProgramCode (Word)
open WordAlgorithmCalc
open ResponseSamplerData (Access Serves)
open RecorderConstructionConnect (saved)
open ResponseSamplerOption (encode)
open TargetReductionSchedule (Num BitCode)
open HonestSuffixCode (payload)
open ChoiceCircuitCodec (save)
open ResponseSamplerResolve (input)
open RecorderConstructionModel (observation)
open MeasuredProgramSpec (record)
open ResponseSamplerLink (Final)
open RecorderConstructionPipeline (seeded Body)
open RecorderConstructionStart (program)
open InverterTapeTheorem (success accepts)
open MeasuredProgramEvents (score)
open RecorderControllerPadded (setup)
open SourceTag (publicTarget single)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
  {cfg : CHVDiscreteCut.Parameters} {t M : ℕ} {floor : Domain I N → ℕ}
  (U : Installation I f q a large floor)

local notation "ctx" => PMF.pure (0 : Fin 1)
local notation "X₀" => system I f q a large
local notation "adr" => bits (d := d) I q a
local notation "nrm" => regular large

structure Device (cfg : CHVDiscreteCut.Parameters) (t M : ℕ) where
  time : ∀ x : Domain I N, Component I f (size x) → Repetition I f (size x) → ℕ
  act : ∀ x : Domain I N, Component I f (size x) → Repetition I f (size x) →
    Bits (labelWidth (size x) (d (size x))) → Plan (Option (Bits (size x))) (2^span U x) (U.k x)
  fuel : ∀ x, a.sender.gates.fuel (size x) ≤ U.k x
  label : ∀ x, labelWidth (size x) (d (size x)) ≤ U.k x
  bounded : ∀ x c j y, M ≤ size x → Bounded (act x c j y) (time x c j)
  live : ∀ (x : Domain I N) c j (v : (Schedule (normal := nrm x) c j ctx).Context), M ≤ size x →
    Final (rel (source I f a large x) (adr x)
        (slice (embedding I f a large x (U.j x) (U.g x))) 0)
      (act x c j (target (b := adr x) c j ctx v)) (time x c j)
      (atTag (X₀ x) c j ctx (calls I f q a cfg t large x c j) v)
  clock : ∀ {Y : Type} {r : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
    (c : ∀ y, Component I f (size (w y))) (j : ∀ y, Repetition I f (size (w y))), Access size message r u w →
    Num r u (fun y => (c y).val) → Num r u (fun y => (j y).val) →
    Num r u (fun y => time (w y) (c y) (j y))
  serves : ∀ {Y : Type} {r : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
    (c : ∀ y, Component I f (size (w y))) (j : ∀ y, Repetition I f (size (w y)))
    (y : ∀ i, Bits (labelWidth (size (w i)) (d (size (w i))))), Access size message r u w →
    Num r u (fun y => (c y).val) → Num r u (fun y => (j y).val) →
    BitCode r u y → (∀ i, M ≤ size (w i)) →
    Serves r u (fun i => act (w i) (c i) (j i) (y i))
      (fun i => time (w i) (c i) (j i)) (fun _ => record)

variable (D : Device U cfg t M) (x : Domain I N)
  (c : Component I f (size x)) (j : Repetition I f (size x)) (y : Bits (d (size x)))

local notation "tag₀" => tag (normal₀ := nrm x) c j y
local notation "seed₀" => seed (normal₀ := nrm x) c j
local notation "initial₀" => setup (size x) a.sender (U.j x) (U.g x) (U.k x)

def body : Body (size x) seed₀ (span U x) (U.k x) :=
  fun z => D.act x c j (target (b := adr x) c j ctx (tag₀ z))

def complete := program initial₀ 1 (seeded (body U D x c j y))

def duration := 1 + (1 + D.time x c j)

theorem bounded (late : M ≤ size x) :
    Bounded (complete U D x c j y) (duration U D x c j) :=
  RecorderConstructionStart.bounded
    (RecorderControllerPadded.setup_bound (size x) a.sender (U.j x) (U.g x) (D.fuel x))
    (RecorderConstructionPipeline.bounded
      (RecorderConstructionModel.seed_fit I f large x c j (D.label x))
      (fun _ => D.bounded x c j _ late))

theorem success_eq (late : M ≤ size x) :
    success (f (size x)) y (observation I f q a cfg t large x c j y) =
      score (fun _ : Bits 0 => complete U D x c j y) (duration U D x c j)
        (accepts (f (size x)) y) :=
  RecorderConstructionPipeline.success_eq (X₀ x) c j (calls I f q a cfg t large x c j) y
    (Q := body U D x c j y) (t := D.time x c j)
    (RecorderControllerPadded.starts I f (size x) (nrm x) a.orientation a.bindingExponent
      (protocol I.wire f) a.sender (adr x) (U.j x) (U.g x))
    (RecorderConstructionModel.mix I f q a large x (U.j x) (U.g x))
    (RecorderConstructionModel.seed_fit I f large x c j (D.label x))
    (fun z => D.live x c j (tag₀ z) late)

end

end OwfCommit.RecorderConstructionDevice
