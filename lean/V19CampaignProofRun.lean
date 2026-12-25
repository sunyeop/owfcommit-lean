import V19CampaignProofSizes
import V19CampaignProofModel
import V19CampaignProofReach
import V19EarlyProofPhysical
import V19MiddleProofUniform

/-! The installed recorder and the query rows share the same sender register. Only outputs actually produced by the first part may be supplied to the next. -/
namespace OwfCommit.V19CampaignProofRun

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

def elapsed := s₀ + V19BranchProofNative.ticks m₀ (cut₀).val

def run := V19MiddleProofPlan.run hf C W P a.sender n₀ h₀ a.orientation a.bindingExponent b₀ c j cfg t (U.k x)
    cut₀ (U.j x) (U.g x) A₀ s₀

theorem first (p : Pick X) (w : Point) (H : Output A₀ s₀ (some (p,w))) :
    (point w).length ≤ z₀ := by
  obtain ⟨h,_,eq⟩ := H
  exact V19EarlyProofInstall.first_length U B₀ x c j (L.fit _) h eq

theorem bounded (y : Bits len₀) : Bounded (run U B x c j y) (elapsed U B x c j) :=
  V19MiddleProofPlan.bounded hf C W P a.sender n₀ h₀ a.orientation a.bindingExponent b₀ c j cfg t (U.k x)
    cut₀ (U.j x) (U.g x) A₀ s₀ y ((B x).queries i₀) (first U B x c j)
    (V19EarlyProofInstall.bounded U B₀ x c j (B x).early)

theorem short (y : Bits len₀) (p : Pick X) (τ : Tape n₀ (d n₀)) (w : Point)
    (out : Output (run U B x c j y) (elapsed U B x c j) (some (p,τ,w))) :
    (point w).length ≤ z₁ :=
  V19MiddleProofPlan.output_length hf C W P a.sender n₀ h₀ a.orientation a.bindingExponent b₀ c j cfg t (U.k x)
    cut₀ (U.j x) (U.g x) A₀ s₀ y (first U B x c j) p τ w out

theorem live (v : (Schedule (normal := h₀) c j ctx).Context) :
    Tracks R₀ R₁ id
      (fun y => Output (run U B x c j (target (b := b₀) c j ctx v)) (elapsed U B x c j) (some y))
      (run U B x c j (target (b := b₀) c j ctx v)) (elapsed U B x c j)
      (readPrefix X c j ctx (calls I f q a cfg t large x c j) v) :=
  tracks G b₀ e₀ 0 step₀
    (V19MiddleProofPlan.live hf C W P a.sender n₀ h₀ a.orientation a.bindingExponent b₀ c j cfg t (U.k x)
    cut₀ (U.j x) (U.g x) A₀ s₀ step₀ ctx v ((B x).queries i₀) (first U B x c j)
      (tracks G b₀ e₀ 0 step₀ (V19EarlyProofInstall.live U B₀ x c j (B x).early)))

end

end OwfCommit.V19CampaignProofRun
