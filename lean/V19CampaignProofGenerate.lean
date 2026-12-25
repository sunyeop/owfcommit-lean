import V19CampaignProofRun

/-! Compute the clock and the prefix plan for each selected copy, uniformly under a change of input coding. -/
namespace OwfCommit.V19CampaignProofGenerate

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
open V19EarlyProofInstall (plan duration cost)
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
open V19CampaignProofRun (run elapsed)
open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19ResponderProofData (Access Serves)
open V19CampaignProofConnect (saved)
open V19ResponderProofOption (encode)
open V19TargetProofSchedule (Num BitCode)
open V19TailProofCode (payload)
open V19PickProofCodec (save)
open V19ResponderProofResolve (input)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
  {hf : Secure f} {C : Code I} {W : WidthCode d} {L : Limits I f a N}
  {cfg : V19CHVDiscreteCut.Parameters} {t : ℕ} {floor : Domain I N → ℕ}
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
local notation "cutCode" => V19TagProof.stopping_depth cfg a.extractionExponent H.fit N₀
  (V19RoutineProofWidth.invoke W H.fit N₀)

include H C₀ J₀

theorem clock : Num r u (fun y => elapsed U B (w y) (c y) (j y)) :=
  V19MiddleProofUniform.clock W cut₀ H.fit N₀ cutCode
    (V19EarlyProofInstall.duration_code U B₀ w c j H C₀ J₀)

theorem serves {y : ∀ i, Bits (labelWidth (size (w i)) (d (size (w i))))}
    (Y₀ : BitCode r u y) :
    Serves r u (fun i => run U B (w i) (c i) (j i) (y i))
      (fun i => elapsed U B (w i) (c i) (j i)) (fun _ => encode (saved save payload)) :=
  V19MiddleProofUniform.serves hf C W P a.sender a.orientation cfg t
    (a := fun _ => a.bindingExponent) (b := b₀) h₀ cut₀ (c := c) (j := j) (y := y)
    (U := fun i => plan U B₀ (w i) (c i) (j i))
    H.fit N₀ (H.get U.width) C₀ J₀ cutCode Y₀ (H.get U.left) (H.get U.right)
    (V19EarlyProofInstall.duration_code U B₀ w c j H C₀ J₀)
    (V19EarlyProofInstall.serves U B₀ w c j H C₀ J₀)

end

end OwfCommit.V19CampaignProofGenerate
