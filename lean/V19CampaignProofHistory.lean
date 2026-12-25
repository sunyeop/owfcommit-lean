import V19CampaignProofChoice
import V19CampaignProofFixed
import V19CoinProofEarlier
import V19RecordProofErase
import V19ResponderProofSafe
import V19TailProofCoins

/-! Generate the earlier receiver tapes at their native distribution and run all ordinary recorder rounds before the selected copy. -/
namespace OwfCommit.V19CampaignProofHistory

open ClassicalInteraction InteractiveHashing Matrix
open V19HeavyParentInstrument (Program)
open V19CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open V19ResponderProofEmbed (route pull_route pull_constant)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open V19ResponderProofLink (Relation Live)
open V19FlowProofPlan (Plan Bounded eval)
open V19PropagateProof (pull pull_continueWith)
open scoped Classical
open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution
open V19CampaignProofDraw (Mixtures Fair)
open V19ResponderProofLink (Final)
open V19CHVSourceInput (selectedProgram RowData)
open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut
open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open V19CampaignProofPrefix
open V19InverterInstrument (terminal atTag challengeAt challenge)
open V19PropagateProof (indicator labels_score)
open V19CHVJointOracle (labels)
open V19CampaignProofDraw (Draw)
open V19CHVSourceInput (choosingProgram prepareProgram)
open V19SelectedSourceIH (copyStart)
open V19HeavyParentInstrument (jobs)
open NativeIHSource (sampleChoice)
open private OwfCommit.V19CHVSourceInput.choiceFintype
  OwfCommit.V19CHVSourceInput.earlierProgram OwfCommit.V19CHVSourceInput.jobsProgram
  from V19CHVSourceInput
open V19CampaignProofEarlier (pull_map)
open V19CampaignProofChoice (prior)
open V19CampaignProofFixed (prepare written random)
open V19RecordProofErase (data Lists projected)
open V19ResponderProofReach (Ready)
open V19ResponderProofDriver (Driver)
open V19ResponderProofPost (total)
open V19PrivateStopping (componentActive)
open V19FreshParent (EarlierCases tape blankParents)
open V19TailProofCoins (draw)
open V19ResponderProofSafe (Safe front)
open V19ResponderProofCodec (Codec)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal₀ : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal₀ sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))

local notation "C₀" => X.recorder.circuit
local notation "ok₀" => (V19Abort.rule I.wire f).valid n
local notation "m₀" => V19SourceExtraction.pivots n (d n)
local notation "w₀" => V19Parameters.output n 0
local notation "len₀" => V19SourceExtraction.labelWidth n (d n)
local notation "Q₀" => Coord X


local notation "A₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "H₀" => total A₀ n R₀
local notation "i₀" => V19MarkedDecomposition.componentCopies A₀ n c j
local notation "begin₀" => copyStart I.wire f n i₀
local notation "D₀" => data X.recorder c
local notation "projection" => projected X.recorder c
local notation "choose₀" => V19ScheduledRecorder.choose (W := X.recorder.W) I f n
local notation "active₀" => componentActive A₀ n c
local notation "coins" => EarlierCases I.wire f n i₀
local notation "cost₀" => V19CoinProofEarlier.width I f n i₀

def selectedTape (coin : coins) := tape I.wire f n normal₀ i₀
  ((fun _ => false),coin) (blankParents I.wire f n normal₀ i₀)

def compiled (coin : coins) :=
  written A₀ n R₀ choose₀ active₀ (selectedTape (normal₀ := normal₀) c j coin) D₀ projection begin₀

def randomTape := Program.draw (PMF.uniformOfFintype coins) (C₀).memory

theorem comparison (E : Option (Coord X) → Operator (C₀).memory) :
    pull (prior X c j) E =
    pull ((randomTape X c j).continueWith (compiled X c j)) E := by
  rw [prior,pull_route,OwfCommit.V19CHVSourceInput.earlierProgram,pull_continueWith,
    randomTape,pull_continueWith]
  rfl

include normal₀ in
theorem earlier_bound : begin₀ ≤ H₀ :=
  (V19SourceClock.start_le_boundary I.wire f n normal₀ i₀).trans
    (V19SourceClock.boundary_lt_horizon I.wire f n normal₀ i₀ R₀).le

variable {p k : ℕ} (P : Driver X.recorder.circuit (Lists X.recorder) (2^p) k)

def step (coin : coins) := prepare P A₀ n R₀ choose₀ active₀
  (selectedTape (normal₀ := normal₀) c j coin) D₀ projection begin₀

def run := bind
  (V19ResponderProofLocal.map (draw p k cost₀) (V19CoinProofEarlier.z I f n i₀))
  1 (step X c j P)

def ticks := 1 + begin₀ * P.block

theorem live (h : Ready P D₀ projection A₀ n R₀ H₀)
    (mix : Mixtures (h.rel 0)) (fit : cost₀ ≤ k) :
    Live (h.rel 0) (h.rel begin₀) id (run X c j P) (ticks X c j P) (prior X c j) := by
  have drawn : Draw (h.rel 0)
      (V19ResponderProofLocal.map (draw p k cost₀) (V19CoinProofEarlier.z I f n i₀)) 1
      (randomTape X c j) :=
    random (V19CoinProofEarlier.z I f n i₀) mix (V19TailProofCoins.law p k _ fit)
  have eq (coin : coins) : Live (h.rel 0) (h.rel begin₀) id (step X c j P coin)
      (begin₀*P.block) (compiled X c j coin) :=
    V19CampaignProofFixed.live P A₀ n R₀ choose₀ active₀
      (selectedTape (normal₀ := normal₀) c j coin) D₀ projection h begin₀
      (earlier_bound (normal₀ := normal₀) c j)
  intro A B a b h
  rw [comparison]
  exact drawn.live (Q := step X c j P) (V := compiled X c j) (f := id) eq A B a b h

theorem bounded {a : Codec X.recorder.circuit (Lists X.recorder)} {B : ℕ}
    (safe : Safe P a A₀ R₀ n B) (fit : cost₀ ≤ k) :
    Bounded (run X c j P) (ticks X c j P) := by
  apply bounded_bind _ _ _ (bounded_map _ _ _ (V19TailProofCoins.bounded _ _ _ fit))
  intro coin
  exact bounded_map _ _ _ (front safe choose₀ active₀
    (selectedTape (normal₀ := normal₀) c j coin) _
    (earlier_bound (normal₀ := normal₀) c j))

end

end OwfCommit.V19CampaignProofHistory
