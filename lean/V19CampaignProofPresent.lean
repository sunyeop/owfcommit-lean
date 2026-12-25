import V19CampaignProofCompile
import V19CampaignProofLarge
import V19CampaignProofSelector

/-! Decode each valid selector directly from the public word. The common recorder and terminal remain uniform after this change of inputs. -/
namespace OwfCommit.V19CampaignProofPresent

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (C : Code I) (W : WidthCode d)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (a : Request interpreter) (t : ℕ)

abbrev ratio := 2 * (V19CHVIdealBound.calibration (I := I) (f := f) ideal).constant
abbrev config := (V19CHVIdealBound.calibration (I := I) (f := f) ideal).cfg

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
  let w := fun i : L₀ => dummy I (n i) (left i)
  obtain ⟨fit,R⟩ := V19CampaignProofLarge.data (I := I) (f := f) (max N M)
    (polynomial W) (hash_sizes C).2.1
  obtain ⟨Y,A,J⟩ := V19CampaignProofSelector.extract f C W val fit R (identity _ _)
  have H := V19FiniteProofDomain.access I C n left fit R
  refine ⟨⟨fun i => span U (w i),fun i => U.k (w i),fun i => duration U D (w i) (c i) (j i),
    fun i => complete U D (w i) (c i) (j i) (y i),
    H.get (V19ResponderProofPhysical.memoryCode (C := C) U),H.get U.width,?_,?_,?_,?_⟩⟩
  · exact V19CampaignProofCompile.clock U D w c j H A J
  · exact fun i => V19CampaignProofDevice.bounded U D (w i) (c i) (j i) (y i) (right i)
  · exact V19CampaignProofCompile.serves U D C W w c j H A J y Y right
  · intro i
    rw [reported_eq I f a t large ideal i.val (left i)]
    exact V19CampaignProofDevice.success_eq U D (w i) (c i) (j i) (y i) (right i)

def Feasible : Prop :=
  ∃ (N M : ℕ) (large : cutoff I f ≤ N) (floor : Domain I N → ℕ)
    (U : Installation I f (ratio ideal) a large floor),
    Nonempty (Device U (config ideal) t M)

include C W in
theorem average (all : ∀ t, Feasible ideal a t) :
    Nonempty (AverageCode I f interpreter (native I f) ideal (explicit d)
      a.sender a.orientation a.bindingExponent a.extractionExponent) := by
  apply V19CampaignProofLarge.average interpreter (native I f) ideal a.sender a.orientation
    a.bindingExponent a.extractionExponent (polynomial W) (hash_sizes C).2.1
  intro t
  obtain ⟨N,M,large,floor,U,⟨D⟩⟩ := all t
  exact ⟨max N M,realize C W ideal a t U D⟩

end

end OwfCommit.V19CampaignProofPresent
