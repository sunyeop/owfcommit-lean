import OwfCommit.Recording.Construction.Compile
import OwfCommit.Recording.Construction.Large
import OwfCommit.Recording.Construction.Selector

/-! Decode each valid selector directly from the public word. The common recorder and terminal remain uniform after this change of inputs. -/
namespace OwfCommit.RecorderConstructionPresent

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
open RecorderConstructionLarge (Large Realization security publicWord)
open HonestImplementationWidth (polynomial hash_sizes)
open RecorderConstructionModel (reported_eq)
open InverterValidExecution (AverageCode)
open TapeSimulationClosure (explicit)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (C : Code I) (W : WidthCode d)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (a : Request interpreter) (t : ℕ)

abbrev ratio := 2 * (CHVIdealBound.calibration (I := I) (f := f) ideal).constant
abbrev config := (CHVIdealBound.calibration (I := I) (f := f) ideal).cfg

variable {N M : ℕ} {large : cutoff I f ≤ N} {floor : Domain I N → ℕ}
  (U : Installation I f (ratio ideal) a large floor) (D : Device U (config ideal) t M)

local notation "L₀" => Large I f (max N M)
local notation "goal₀" => Realization interpreter (native I f) ideal a.sender a.orientation
  a.bindingExponent a.extractionExponent t

include C W U D in
theorem realize : Nonempty (goal₀ (max N M)) := by
  let val := fun i : L₀ => i.val
  let n := fun i : L₀ => i.val.n
  let c := fun i : L₀ => i.val.slot.1
  let j := fun i : L₀ => i.val.slot.2
  let y := fun i : L₀ => i.val.y
  have left (i : L₀) : N ≤ n i := (Nat.le_max_left _ _).trans i.property
  have right (i : L₀) : M ≤ n i := (Nat.le_max_right _ _).trans i.property
  let w := fun i : L₀ => onesInput I (n i) (left i)
  obtain ⟨fit,R⟩ := RecorderConstructionLarge.data (I := I) (f := f) (max N M)
    (polynomial W) (hash_sizes C).2.1
  obtain ⟨Y,A,J⟩ := RecorderConstructionSelector.extract f C W val fit R (identity _ _)
  have H := ControllerBoundDomain.access I C n left fit R
  refine ⟨⟨fun i => span U (w i),fun i => U.k (w i),fun i => duration U D (w i) (c i) (j i),
    fun i => complete U D (w i) (c i) (j i) (y i),
    H.get (ResponseSamplerPhysical.memoryCode (C := C) U),H.get U.width,?_,?_,?_,?_⟩⟩
  · exact RecorderConstructionCompile.clock U D w c j H A J
  · exact fun i => RecorderConstructionDevice.bounded U D (w i) (c i) (j i) (y i) (right i)
  · exact RecorderConstructionCompile.serves U D C W w c j H A J y Y right
  · intro i
    rw [reported_eq I f a t large ideal i.val (left i)]
    exact RecorderConstructionDevice.success_eq U D (w i) (c i) (j i) (y i) (right i)

def Feasible : Prop :=
  ∃ (N M : ℕ) (large : cutoff I f ≤ N) (floor : Domain I N → ℕ)
    (U : Installation I f (ratio ideal) a large floor),
    Nonempty (Device U (config ideal) t M)

include C W in
theorem average (all : ∀ t, Feasible ideal a t) :
    Nonempty (AverageCode I f interpreter (native I f) ideal (explicit d)
      a.sender a.orientation a.bindingExponent a.extractionExponent) := by
  apply RecorderConstructionLarge.average interpreter (native I f) ideal a.sender a.orientation
    a.bindingExponent a.extractionExponent (polynomial W) (hash_sizes C).2.1
  intro t
  obtain ⟨N,M,large,floor,U,⟨D⟩⟩ := all t
  exact ⟨max N M,realize C W ideal a t U D⟩

end

end OwfCommit.RecorderConstructionPresent
