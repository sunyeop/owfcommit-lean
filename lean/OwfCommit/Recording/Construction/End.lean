import OwfCommit.Recording.Construction.Device
import OwfCommit.Extraction.TaggedChallenge.Plan
import OwfCommit.Arguments.OpeningDevices.DomainAPI

/-! Give the recorder, the row queries, and the checked opening the same register. Each stage has a public duration independent of the measured transcript. -/
namespace OwfCommit.RecorderConstructionEnd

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
open RecorderConstructionRun (run elapsed)
open StackProgramCode (Word)
open WordAlgorithmCalc
open ResponseSamplerData (Access Serves)
open RecorderConstructionConnect (saved)
open ResponseSamplerOption (encode)
open TargetReductionSchedule (Num BitCode)
open HonestSuffixCode (payload)
open ChoiceCircuitCodec (save)
open ResponseSamplerResolve (input)
open OpeningDeviceDomainAPI (Bucket Plans)
open ResponseSamplerLink (Final)
open RecorderConstructionDevice (Device)
open MeasuredProgramSpec (record)
open WordAlgorithmJoin (plus)
open QuerySuffixSize (ticks)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
  {hf : Secure f} {C : Code I} {W : WidthCode d} {L : Limits I f a N}
  {cfg : CHVDiscreteCut.Parameters} {t : ℕ} {floor : Domain I N → ℕ}
  (U : Installation I f q a large floor)
  (B : ∀ x, Space hf C W q large cfg t L (cost I f q a large) x (U.k x))

local notation "P" => protocol I.wire f
local notation "B₀" => (fun x => (B x).ordinary)

variable {M : ℕ} (E : Plans I f q a large U.j U.g U.k)
    (R : Bucket I f q a large L.cap M U.j U.g U.k E)

local notation "terminal" => OpeningDeviceDomainAPI.duration I f q a large

variable (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "n₀" => size x
local notation "h₀" => regular large x
local notation "X" => system I f q a large x
local notation "G" => source I f a large x
local notation "b₀" => bits (d := d) I q a x
local notation "i₀" => componentCopies (ProtocolGrid.schedule I.wire f) n₀ c j
local notation "step₀" => copyStart I.wire f n₀ i₀
local notation "e₀" => embedding I f a large x (U.j x) (U.g x)
local notation "R₀" => rel G b₀ (slice e₀) 0
local notation "R₁" => rel G b₀ (slice e₀) step₀
local notation "m₀" => pivots n₀ (d n₀)
local notation "cut₀" => depth (d := d) a cfg n₀
local notation "s₀" => duration U B₀ x c j
local notation "A₀" => plan U B₀ x c j
local notation "ctx" => PMF.pure (0 : Fin 1)
local notation "len₀" => labelWidth n₀ (d n₀)
local notation "z₀" => prior I f a L.traffic n₀
local notation "z₁" => queried I f a L.traffic n₀
local notation "pre" => run U B x c j
local notation "used" => elapsed U B x c j
local notation "last" => E x c j

def time := used + (ticks I f n₀ + terminal x)

def act (y : Bits len₀) :=
  TaggedChallenge.run h₀ a.orientation a.bindingExponent P a.sender b₀ (U.k x) (U.j x) (U.g x) i₀ (pre y) used (last y)

theorem short (y : Bits len₀) :
    TaggedChallenge.Short h₀ a.orientation a.bindingExponent P a.sender b₀ (U.k x) (U.j x) (U.g x) (pre y) used z₁ :=
  RecorderConstructionRun.short U B x c j y

include R in
theorem bounded (y : Bits len₀) :
    Bounded (act U B E x c j y) (time U B x c j) :=
  TaggedChallenge.bounded h₀ a.orientation a.bindingExponent P a.sender b₀ (U.k x) (U.j x) (U.g x) i₀ (pre y) used (last y)
    (z := z₁) (t := terminal x) (RecorderConstructionRun.bounded U B x c j y)
    (short U B x c j y) (B x).ordinary.gates (B x).label
    (fun p τ z _ => R.bounded x c j y p τ z)

end

end OwfCommit.RecorderConstructionEnd
