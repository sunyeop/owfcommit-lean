import OwfCommit.Recording.Construction.Close
import OwfCommit.Recording.Construction.Present
import OwfCommit.Recording.Controller.Full
import OwfCommit.Arguments.OpeningDevices.Domain

/-! For each sender and requested accuracy, construct one uniform program for all lengths and public copy choices. -/
namespace OwfCommit.RecorderConstructionEndpoint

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
open RecorderConstructionPresent (ratio config Feasible)
open RecorderControllerFull (common)
open RecorderConstructionClose (equipment)
open RecorderConstructionReserve (place)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : Secure f) (C : Code I) (W : WidthCode d)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (a : Request interpreter) (t : ℕ)


include hf C W

theorem feasible : Feasible ideal a t := by
  obtain ⟨N,stages⟩ := common I f (ratio ideal) a hf C W
  obtain ⟨large,P,H,install⟩ := stages N le_rfl
  obtain ⟨L⟩ := RecorderConstructionSizes.sizes a N hf C W
  obtain ⟨floor,code,room⟩ := RecorderConstructionSizes.reserve hf C W (ratio ideal)
    large (config ideal) t L (cost I f (ratio ideal) a large)
    (PrefixCircuitInstall.cost_code I f (ratio ideal) a large C W)
  obtain ⟨M,Q,K,finish⟩ := OpeningDeviceDomain.ready I f (ratio ideal) a large hf C W L.code
  obtain ⟨U,slots⟩ := place C H install K code
  obtain ⟨E,ok⟩ := finish U.left U.right U.width slots
  exact ⟨N,M,large,floor,U,⟨equipment U (fun x => room x (U.k x) (U.fits x)) E ok⟩⟩

theorem average :
    Nonempty (AverageCode I f interpreter (native I f) ideal (explicit d)
      a.sender a.orientation a.bindingExponent a.extractionExponent) :=
  RecorderConstructionPresent.average C W ideal a (feasible hf C W ideal a)

end

end OwfCommit.RecorderConstructionEndpoint
