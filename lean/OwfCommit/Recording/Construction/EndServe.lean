import OwfCommit.Recording.Construction.End
import OwfCommit.Extraction.TaggedChallenge.Serves
import OwfCommit.Arguments.OpeningDevices.DomainLast

/-! The complete tagged computation admits a common generator. Its terminal is called only on records below the previously chosen length bound. -/
namespace OwfCommit.RecorderConstructionEndServe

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

variable {Y : Type} {r : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
  (c : ∀ y, Component I f (size (w y))) (j : ∀ y, Repetition I f (size (w y)))
  (H : Access size message r u w)
  (C₀ : Num r u (fun y => (c y).val)) (J₀ : Num r u (fun y => (j y).val))

local notation "n₀" => (fun y => size (w y))
local notation "h₀" => (fun y => regular large (w y))
local notation "cut₀" => (fun y => depth (d := d) a cfg (size (w y)))
local notation "b₀" => (fun y => bits (d := d) I q a (w y))
local notation "N₀" => H.get (input C N).2.1
local notation "cutCode" => SourceTag.stopping_depth cfg a.extractionExponent H.fit N₀
  (WordAlgorithmWidth.invoke W H.fit N₀)

include H C₀ J₀
include R

theorem clock : Num r u (fun y => time U B (w y) (c y) (j y)) :=
  plus H.fit (RecorderConstructionGenerate.clock U B w c j H C₀ J₀)
    (plus H.fit (QuerySuffixSize.ticks_code C W f H.fit N₀) (H.get R.clock))

theorem serves (y : ∀ i, Bits (labelWidth (size (w i)) (d (size (w i)))))
    (Y₀ : BitCode r u y) (late : ∀ i, M ≤ size (w i)) :
    Serves r u (fun i => act U B E (w i) (c i) (j i) (y i))
      (fun i => time U B (w i) (c i) (j i)) (fun _ => record) := by
  let copy := fun i => componentCopies (ProtocolGrid.schedule I.wire f) (size (w i)) (c i) (j i)
  have cc := TargetReductionSelect.component f C W (c := c) (j := j) H.fit N₀ C₀ J₀
  have S := RecorderConstructionGenerate.clock U B w c j H C₀ J₀
  have pre := RecorderConstructionGenerate.serves U B w c j H C₀ J₀ (y := y) Y₀
  refine TaggedChallenge.serves hf C W P a.sender
    (a := fun _ => a.bindingExponent) (b := b₀) (normal := h₀) (sign := a.orientation)
    (i := copy) (z := fun i => queried I f a L.traffic (size (w i)))
    (t := fun i => terminal (w i))
    (fun i => run U B (w i) (c i) (j i) (y i))
    (fun i => E (w i) (c i) (j i) (y i))
    H.fit N₀ (H.get U.width) S (H.get U.left) (H.get U.right) cc pre
    (fun i => short U B (w i) (c i) (j i) (y i)) ?_
  intro Z m v p pick τ x A D T Q F₀
  exact OpeningDeviceDomainLast.last R w c j y H C₀ J₀ Y₀ late p pick τ x A D T Q
    (fun z => (F₀ z).trans (L.ample _))

end

end OwfCommit.RecorderConstructionEndServe
