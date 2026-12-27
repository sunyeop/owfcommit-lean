import OwfCommit.Recording.Construction.Run

/-! Compute the clock and the prefix plan for each selected copy, uniformly under a change of input coding. -/
namespace OwfCommit.RecorderConstructionGenerate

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

theorem clock : Num r u (fun y => elapsed U B (w y) (c y) (j y)) :=
  SelectedQueryUniform.clock W cut₀ H.fit N₀ cutCode
    (PrefixCircuitInstall.duration_code U B₀ w c j H C₀ J₀)

theorem serves {y : ∀ i, Bits (labelWidth (size (w i)) (d (size (w i))))}
    (Y₀ : BitCode r u y) :
    Serves r u (fun i => run U B (w i) (c i) (j i) (y i))
      (fun i => elapsed U B (w i) (c i) (j i)) (fun _ => encode (saved save payload)) :=
  SelectedQueryUniform.serves hf C W P a.sender a.orientation cfg t
    (a := fun _ => a.bindingExponent) (b := b₀) h₀ cut₀ (c := c) (j := j) (y := y)
    (U := fun i => plan U B₀ (w i) (c i) (j i))
    H.fit N₀ (H.get U.width) C₀ J₀ cutCode Y₀ (H.get U.left) (H.get U.right)
    (PrefixCircuitInstall.duration_code U B₀ w c j H C₀ J₀)
    (PrefixCircuitInstall.serves U B₀ w c j H C₀ J₀)

end

end OwfCommit.RecorderConstructionGenerate
