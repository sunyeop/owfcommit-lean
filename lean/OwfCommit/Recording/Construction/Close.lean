import OwfCommit.Recording.Construction.EndServe
import OwfCommit.Extraction.TaggedChallenge.Basic

/-! Supply each registered query with its checked terminal on the same copy and at the same physical time. -/
namespace OwfCommit.RecorderConstructionClose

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
open RecorderConstructionEnd (act time short)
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

include R in
theorem exact_read (v : (Schedule (normal := h₀) c j ctx).Context) (large₀ : M ≤ size x) :
    Final R₀ (act U B E x c j (target (b := b₀) c j ctx v)) (time U B x c j)
      (atTag X c j ctx (calls I f q a cfg t large x c j) v) := by
  let y := target (b := b₀) c j ctx v
  refine TaggedChallenge.final h₀ a.orientation a.bindingExponent P a.sender b₀ (U.k x) (U.j x) (U.g x)
    c j ctx (calls I f q a cfg t large x c j) v (pre y) used (E x c j y)
    (z := z₁) (t := terminal x)
    (RecorderConstructionRun.live U B x c j v) (short U B x c j y)
    (B x).ordinary.gates (B x).label ?_
  intro p τ w valid
  exact R.final x c j y p τ w large₀ (valid.trans (L.ample x)) ctx v.1

def equipment : Device U cfg t M where
  time := time U B
  act := act U B E
  fuel x := (B x).ordinary.gates
  label x := (B x).label
  bounded x c j y _ := RecorderConstructionEnd.bounded U B E R x c j y
  live x c j v late := exact_read U B E R x c j v late
  clock w c j H A J := RecorderConstructionEndServe.clock U B E R w c j H A J
  serves w c j y H A J Y late := RecorderConstructionEndServe.serves U B E R w c j H A J y Y late

end

end OwfCommit.RecorderConstructionClose
