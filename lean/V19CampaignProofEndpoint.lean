import V19CampaignProofClose
import V19CampaignProofPresent
import V19RecordProofFull
import V19FinalProofDomain

/-! For each sender and requested accuracy, construct one uniform program for all lengths and public copy choices. -/
namespace OwfCommit.V19CampaignProofEndpoint

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19UniformSender (interpreter)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofRoutines (source memory embedding)
open V19CampaignProofInput (Case)
open V19EndProofDilation (native)
open V19CampaignProofCode (reported)
open V19RecordProofSetup (rel)
open V19RecordProofNative (slice)
open V19CHVPrefixExecution (Schedule Queries Pick Coord)
open V19SourceExtraction (pivots)
open V19CampaignProofPipeline (seed tag)
open V19CampaignProofDraw (Mixtures)
open V19PropagateProof (precision precision_pos runQueries)
open V19InverterInstrument (challenge atTag)
open V19CHVJointOracle (labels)
open V19PooledInverterInstrument (Component Repetition)
open V19FiniteProofDomain (dummy)
open scoped Classical
open V19PublicTheorem (protocol)
open V19FairTapeMachine (WidthCode)
open V19PadProofNormalize (Secure)
open V19ResponderProofPlacement (Installation)
open V19ResponderProofResolve (device)
open V19ResponderProofMachine (span)
open V19CampaignProofModel (bits system depth calls)
open V19CampaignProofSizes (Limits Space regular prior queried)
open V19EarlyProofInstall (cost)
open V19CampaignProofReach (tracks)
open V19CampaignProofSupport (Output)
open V19CampaignProofPrefix (readPrefix)
open V19ResponderProofLink (Live)
open V19ResponderProofSubset (Tracks)
open V19FlowProofPlan (Plan Bounded)
open V19CHVPrefixExecution (Tape target)
open V19SourceExtraction (labelWidth)
open V19TailProofCode (point Point)
open V19MarkedDecomposition (componentCopies)
open V19SelectedSourceIH (copyStart)

open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19ResponderProofData (Access Serves)
open V19CampaignProofConnect (saved)
open V19ResponderProofOption (encode)
open V19TargetProofSchedule (Num BitCode)
open V19TailProofCode (payload)
open V19PickProofCodec (save)
open V19ResponderProofResolve (input)
open V19CampaignProofModel (observation)
open V19FlowProofSpec (record)
open V19ResponderProofLink (Final)
open V19CampaignProofPipeline (seeded Body)
open V19CampaignProofStart (program)
open V19InverterTapeTheorem (success accepts)
open V19FlowProofEvents (score)
open V19RecordProofPadded (setup)
open V19TagProof (publicTarget single)
open V19CampaignProofDevice (Device body complete duration)
open V19CampaignProofUniform (Generates)
open V19RoutineProofJoin (plus number)
open V19CampaignProofLarge (Large Realization security publicWord)
open V19HonestProofWidth (polynomial hash_sizes)
open V19CampaignProofModel (reported_eq)
open V19InverterValidExecution (AverageCode)
open V19TapeProofClosure (explicit)
open V19CampaignProofPresent (ratio config Feasible)
open V19RecordProofFull (common)
open V19CampaignProofClose (equipment)
open V19CampaignProofReserve (place)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : Secure f) (C : Code I) (W : WidthCode d)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (a : Request interpreter) (t : ℕ)


include hf C W

theorem feasible : Feasible ideal a t := by
  obtain ⟨N,stages⟩ := common I f (ratio ideal) a hf C W
  obtain ⟨large,P,H,install⟩ := stages N le_rfl
  obtain ⟨L⟩ := V19CampaignProofSizes.sizes a N hf C W
  obtain ⟨floor,code,room⟩ := V19CampaignProofSizes.reserve hf C W (ratio ideal)
    large (config ideal) t L (cost I f (ratio ideal) a large)
    (V19EarlyProofInstall.cost_code I f (ratio ideal) a large C W)
  obtain ⟨M,Q,K,finish⟩ := V19FinalProofDomain.ready I f (ratio ideal) a large hf C W L.code
  obtain ⟨U,slots⟩ := place C H install K code
  obtain ⟨E,ok⟩ := finish U.left U.right U.width slots
  exact ⟨N,M,large,floor,U,⟨equipment U (fun x => room x (U.k x) (U.fits x)) E ok⟩⟩

theorem average :
    Nonempty (AverageCode I f interpreter (native I f) ideal (explicit d)
      a.sender a.orientation a.bindingExponent a.extractionExponent) :=
  V19CampaignProofPresent.average C W ideal a (feasible hf C W ideal a)

end

end OwfCommit.V19CampaignProofEndpoint
