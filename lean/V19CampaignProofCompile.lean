import V19CampaignProofDevice

/-! The label can be generated from the recorded seed and the public challenge. The same generator handles every pair of public indices. -/
namespace OwfCommit.V19CampaignProofCompile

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
  {cfg : V19CHVDiscreteCut.Parameters} {t M : ℕ} {floor : Domain I N → ℕ}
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
  have label := V19TagProof.serialized h c' j' C G.fit (G.get N₀) (G.get C₀)
    (y := y') (s := z) (G.get Y₀) T b
  exact D.serves _ c' j' (fun i => @publicTarget d F I f (n i) (h i) (c' i) (j' i)
    (b i) (y' i) (z i)) (H.trans G) (G.get C₀) (G.get J₀) label (fun i => late (p i))

include W in
theorem serves :
    Serves r u (fun i => complete U D (w i) (c i) (j i) (y i))
      (fun i => duration U D (w i) (c i) (j i)) (fun _ => record) := by
  have mem := H.get (V19ResponderProofPhysical.memoryCode (C := C) U)
  have seedCode := V19TagProof.seed h₀ c j C H.fit N₀
    (V19RoutineProofWidth.invoke W H.fit N₀) C₀
  have init := V19RecordProofPadded.initial (k := fun i => U.k (w i)) a.sender H.fit N₀
    (V19SendProofUniform.sizes a.sender H.fit N₀).1 (H.get U.left) (H.get U.right)
  exact V19CampaignProofUniform.complete H.fit mem (H.get U.width) seedCode (number H.fit 1)
    init (generates U D C w c j H C₀ J₀ y Y₀ late)

end

end OwfCommit.V19CampaignProofCompile
