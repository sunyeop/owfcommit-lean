import OwfCommit.Recording.Construction.Device

/-! The label can be generated from the recorded seed and the public challenge. The same generator handles every pair of public indices. -/
namespace OwfCommit.RecorderConstructionCompile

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
open PrefixCircuitInstall (cost)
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
open RecorderConstructionDevice (Device body complete duration)
open RecorderConstructionUniform (Generates)
open WordAlgorithmJoin (plus number)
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

variable (D : Device U cfg t M) (C : Code I) (W : WidthCode d)
  {Y : Type} {r : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
  (c : ∀ y, Component I f (size (w y))) (j : ∀ y, Repetition I f (size (w y)))
  (H : Access size message r u w)
  (C₀ : Num r u (fun y => (c y).val)) (J₀ : Num r u (fun y => (j y).val))

local notation "n₀" => (fun y => size (w y))
local notation "h₀" => (fun y => regular large (w y))
local notation "N₀" => H.get (input C N).2.1

include H C₀ J₀

theorem clock : Num r u (fun y => duration U D (w y) (c y) (j y)) :=
  plus H.fit (number H.fit 1) (plus H.fit (number H.fit 1) (D.clock w c j H C₀ J₀))

variable (y : ∀ i, Bits (d (size (w i)))) (Y₀ : BitCode r u y) (late : ∀ i, M ≤ size (w i))
include C Y₀ late

theorem generates : Generates r u (fun i => body U D (w i) (c i) (j i) (y i))
    (fun i => D.time (w i) (c i) (j i)) := by
  intro Z l v p z G T
  let n := fun i => size (w (p i))
  let b := fun i => adr (w (p i))
  let h := fun i => nrm (w (p i))
  let c' := fun i => c (p i)
  let j' := fun i => j (p i)
  let y' := fun i => y (p i)
  have label := SourceTag.serialized h c' j' C G.fit (G.get N₀) (G.get C₀)
    (y := y') (s := z) (G.get Y₀) T b
  exact D.serves _ c' j' (fun i => @publicTarget d F I f (n i) (h i) (c' i) (j' i)
    (b i) (y' i) (z i)) (H.trans G) (G.get C₀) (G.get J₀) label (fun i => late (p i))

include W in
theorem serves :
    Serves r u (fun i => complete U D (w i) (c i) (j i) (y i))
      (fun i => duration U D (w i) (c i) (j i)) (fun _ => record) := by
  have mem := H.get (ResponseSamplerPhysical.memoryCode (C := C) U)
  have seedCode := SourceTag.seed h₀ c j C H.fit N₀
    (WordAlgorithmWidth.invoke W H.fit N₀) C₀
  have init := RecorderControllerPadded.initial (k := fun i => U.k (w i)) a.sender H.fit N₀
    (SenderCircuitUniform.sizes a.sender H.fit N₀).1 (H.get U.left) (H.get U.right)
  exact RecorderConstructionUniform.complete H.fit mem (H.get U.width) seedCode (number H.fit 1)
    init (generates U D C w c j H C₀ J₀ y Y₀ late)

end

end OwfCommit.RecorderConstructionCompile
