import V19CampaignProofGenerate
import V19CampaignProofUniform
import V19TagProofTarget

/-! Add the physical initialization and the public seed to the per-tag routine, and recover the observed success probability at each copy. -/
namespace OwfCommit.V19CampaignProofDevice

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

structure Device (cfg : V19CHVDiscreteCut.Parameters) (t M : ℕ) where
  time : ∀ x : Domain I N, Component I f (size x) → Repetition I f (size x) → ℕ
  act : ∀ x : Domain I N, Component I f (size x) → Repetition I f (size x) →
    Bits (labelWidth (size x) (d (size x))) → Plan (Option (Bits (size x))) (2^span U x) (U.k x)
  fuel : ∀ x, a.sender.gates.fuel (size x) ≤ U.k x
  label : ∀ x, labelWidth (size x) (d (size x)) ≤ U.k x
  bounded : ∀ x c j y, M ≤ size x → Bounded (act x c j y) (time x c j)
  live : ∀ (x : Domain I N) c j (v : (Schedule (normal := nrm x) c j ctx).Context), M ≤ size x →
    Final (rel (source I f a large x) (adr x)
        (slice (embedding I f a large x (U.j x) (U.g x))) 0)
      (act x c j (target (b := adr x) c j ctx v)) (time x c j)
      (atTag (X₀ x) c j ctx (calls I f q a cfg t large x c j) v)
  clock : ∀ {Y : Type} {r : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
    (c : ∀ y, Component I f (size (w y))) (j : ∀ y, Repetition I f (size (w y))), Access size message r u w →
    Num r u (fun y => (c y).val) → Num r u (fun y => (j y).val) →
    Num r u (fun y => time (w y) (c y) (j y))
  serves : ∀ {Y : Type} {r : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
    (c : ∀ y, Component I f (size (w y))) (j : ∀ y, Repetition I f (size (w y)))
    (y : ∀ i, Bits (labelWidth (size (w i)) (d (size (w i))))), Access size message r u w →
    Num r u (fun y => (c y).val) → Num r u (fun y => (j y).val) →
    BitCode r u y → (∀ i, M ≤ size (w i)) →
    Serves r u (fun i => act (w i) (c i) (j i) (y i))
      (fun i => time (w i) (c i) (j i)) (fun _ => record)

variable (D : Device U cfg t M) (x : Domain I N)
  (c : Component I f (size x)) (j : Repetition I f (size x)) (y : Bits (d (size x)))

local notation "tag₀" => tag (normal₀ := nrm x) c j y
local notation "seed₀" => seed (normal₀ := nrm x) c j
local notation "initial₀" => setup (size x) a.sender (U.j x) (U.g x) (U.k x)

def body : Body (size x) seed₀ (span U x) (U.k x) :=
  fun z => D.act x c j (target (b := adr x) c j ctx (tag₀ z))

def complete := program initial₀ 1 (seeded (body U D x c j y))

def duration := 1 + (1 + D.time x c j)

theorem bounded (late : M ≤ size x) :
    Bounded (complete U D x c j y) (duration U D x c j) :=
  V19CampaignProofStart.bounded
    (V19RecordProofPadded.setup_bound (size x) a.sender (U.j x) (U.g x) (D.fuel x))
    (V19CampaignProofPipeline.bounded
      (V19CampaignProofModel.seed_fit I f large x c j (D.label x))
      (fun _ => D.bounded x c j _ late))

theorem success_eq (late : M ≤ size x) :
    success (f (size x)) y (observation I f q a cfg t large x c j y) =
      score (fun _ : Bits 0 => complete U D x c j y) (duration U D x c j)
        (accepts (f (size x)) y) :=
  V19CampaignProofPipeline.success_eq (X₀ x) c j (calls I f q a cfg t large x c j) y
    (Q := body U D x c j y) (t := D.time x c j)
    (V19RecordProofPadded.starts I f (size x) (nrm x) a.orientation a.bindingExponent
      (protocol I.wire f) a.sender (adr x) (U.j x) (U.g x))
    (V19CampaignProofModel.mix I f q a large x (U.j x) (U.g x))
    (V19CampaignProofModel.seed_fit I f large x c j (D.label x))
    (fun z => D.live x c j (tag₀ z) late)

end

end OwfCommit.V19CampaignProofDevice
