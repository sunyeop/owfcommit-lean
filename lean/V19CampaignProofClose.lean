import V19CampaignProofEndServe
import V19LateProof

/-! Supply each registered query with its checked terminal on the same copy and at the same physical time. -/
namespace OwfCommit.V19CampaignProofClose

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
open V19FinalProofDomainAPI (Bucket Plans)
open V19ResponderProofLink (Final)
open V19CampaignProofDevice (Device)
open V19FlowProofSpec (record)
open V19RoutineProofJoin (plus)
open V19AfterProofSize (ticks)
open V19CampaignProofEnd (act time short)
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

variable {M : ℕ} (E : Plans I f q a large U.j U.g U.k)
    (R : Bucket I f q a large L.cap M U.j U.g U.k E)

local notation "terminal" => V19FinalProofDomainAPI.duration I f q a large

variable (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "n₀" => size x
local notation "h₀" => regular large x
local notation "X" => system I f q a large x
local notation "G" => source I f a large x
local notation "b₀" => bits (d := d) I q a x
local notation "i₀" => componentCopies (V19Grid.schedule I.wire f) n₀ c j
local notation "step₀" => copyStart I.wire f n₀ i₀
local notation "e₀" => embedding I f a large x (U.j x) (U.g x)
local notation "R₀" => rel G b₀ (slice e₀) 0
local notation "R₁" => rel G b₀ (slice e₀) step₀
local notation "m₀" => pivots n₀ (d n₀)
local notation "cut₀" => depth (d := d) a cfg n₀
local notation "s₀" => duration U B₀ x c j
local notation "A₀" => plan U B₀ x c j
local notation "ctx" => PMF.pure (0 : Fin 1)
local notation "len₀" => labelWidth n₀ (d n₀)
local notation "z₀" => prior I f a L.traffic n₀
local notation "z₁" => queried I f a L.traffic n₀

local notation "pre" => run U B x c j
local notation "used" => elapsed U B x c j

include R in
theorem exact_read (v : (Schedule (normal := h₀) c j ctx).Context) (large₀ : M ≤ size x) :
    Final R₀ (act U B E x c j (target (b := b₀) c j ctx v)) (time U B x c j)
      (atTag X c j ctx (calls I f q a cfg t large x c j) v) := by
  let y := target (b := b₀) c j ctx v
  refine V19LateProof.final h₀ a.orientation a.bindingExponent P a.sender b₀ (U.k x) (U.j x) (U.g x)
    c j ctx (calls I f q a cfg t large x c j) v (pre y) used (E x c j y)
    (z := z₁) (t := terminal x)
    (V19CampaignProofRun.live U B x c j v) (short U B x c j y)
    (B x).ordinary.gates (B x).label ?_
  intro p τ w valid
  exact R.final x c j y p τ w large₀ (valid.trans (L.ample x)) ctx v.1

def equipment : Device U cfg t M where
  time := time U B
  act := act U B E
  fuel x := (B x).ordinary.gates
  label x := (B x).label
  bounded x c j y _ := V19CampaignProofEnd.bounded U B E R x c j y
  live x c j v late := exact_read U B E R x c j v late
  clock w c j H A J := V19CampaignProofEndServe.clock U B E R w c j H A J
  serves w c j y H A J Y late := V19CampaignProofEndServe.serves U B E R w c j H A J y Y late

end

end OwfCommit.V19CampaignProofClose
