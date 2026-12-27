import OwfCommit.Recording.Construction.Choice
import OwfCommit.Recording.Construction.Fixed
import OwfCommit.Extraction.ReceiverCoins.Earlier
import OwfCommit.Recording.Controller.Erase
import OwfCommit.Recording.ResponseSampler.Safe
import OwfCommit.Extraction.HonestSuffix.Coins

/-! Generate the earlier receiver tapes at their native distribution and run all ordinary recorder rounds before the selected copy. -/
namespace OwfCommit.RecorderConstructionHistory

open ClassicalInteraction InteractiveHashing Matrix
open HeavyParentInstrument (Program)
open CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open ResponseSamplerEmbed (route pull_route pull_constant)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open ResponseSamplerLink (Relation Live)
open MeasuredProgramPlan (Plan Bounded eval)
open EffectBound (pull pull_continueWith)
open scoped Classical
open PublicHashKey OperationalPooledCHV CHVPrefixExecution
open RecorderConstructionDraw (Mixtures Fair)
open ResponseSamplerLink (Final)
open CHVSourceInput (selectedProgram RowData)
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open RecorderConstructionPrefix
open InverterInstrument (terminal atTag challengeAt challenge)
open EffectBound (indicator labels_score)
open CHVJointOracle (labels)
open RecorderConstructionDraw (Draw)
open CHVSourceInput (choosingProgram prepareProgram)
open SelectedSourceIH (copyStart)
open HeavyParentInstrument (jobs)
open NativeIHSource (sampleChoice)
open private OwfCommit.CHVSourceInput.choiceFintype
  OwfCommit.CHVSourceInput.earlierProgram OwfCommit.CHVSourceInput.jobsProgram
  from OwfCommit.Extraction.CHV.SourceInput
open RecorderConstructionEarlier (pull_map)
open RecorderConstructionChoice (prior)
open RecorderConstructionFixed (prepare written random)
open RecorderControllerErase (data Lists projected)
open ResponseSamplerReach (Ready)
open ResponseSamplerDriver (Driver)
open ResponseSamplerPost (total)
open PrivateStopping (componentActive)
open FreshParent (EarlierCases tape blankParents)
open HonestSuffixCoins (draw)
open ResponseSamplerSafe (Safe front)
open ResponseSamplerCodec (Codec)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal₀ : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal₀ sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

local notation "C₀" => X.recorder.circuit
local notation "ok₀" => (ExchangeGrammar.rule I.wire f).valid n
local notation "m₀" => TreeSourceExtraction.pivots n (d n)
local notation "w₀" => ThresholdParameters.output n 0
local notation "len₀" => TreeSourceExtraction.labelWidth n (d n)
local notation "Q₀" => Coord X


local notation "A₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "H₀" => total A₀ n R₀
local notation "i₀" => MarkedDecomposition.componentCopies A₀ n c j
local notation "begin₀" => copyStart I.wire f n i₀
local notation "D₀" => data X.recorder c
local notation "projection" => projected X.recorder c
local notation "choose₀" => PreKeyRecorder.choose (W := X.recorder.W) I f n
local notation "active₀" => componentActive A₀ n c
local notation "coins" => EarlierCases I.wire f n i₀
local notation "cost₀" => SourceCoinsEarlier.width I f n i₀

def selectedTape (coin : coins) := tape I.wire f n normal₀ i₀
  ((fun _ => false),coin) (blankParents I.wire f n normal₀ i₀)

def compiled (coin : coins) :=
  written A₀ n R₀ choose₀ active₀ (selectedTape (normal₀ := normal₀) c j coin) D₀ projection begin₀

def randomTape := Program.draw (PMF.uniformOfFintype coins) (C₀).memory

theorem comparison (E : Option (Coord X) → Operator (C₀).memory) :
    pull (prior X c j) E =
    pull ((randomTape X c j).continueWith (compiled X c j)) E := by
  rw [prior,pull_route,OwfCommit.CHVSourceInput.earlierProgram,pull_continueWith,
    randomTape,pull_continueWith]
  rfl

include normal₀ in
theorem earlier_bound : begin₀ ≤ H₀ :=
  (SourceCompletion.start_le_boundary I.wire f n normal₀ i₀).trans
    (SourceCompletion.boundary_lt_horizon I.wire f n normal₀ i₀ R₀).le

variable {p k : ℕ} (P : Driver X.recorder.circuit (Lists X.recorder) (2^p) k)

def step (coin : coins) := prepare P A₀ n R₀ choose₀ active₀
  (selectedTape (normal₀ := normal₀) c j coin) D₀ projection begin₀

def run := bind
  (ResponseSamplerLocal.map (draw p k cost₀) (SourceCoinsEarlier.z I f n i₀))
  1 (step X c j P)

def ticks := 1 + begin₀ * P.block

theorem live (h : Ready P D₀ projection A₀ n R₀ H₀)
    (mix : Mixtures (h.rel 0)) (fit : cost₀ ≤ k) :
    Live (h.rel 0) (h.rel begin₀) id (run X c j P) (ticks X c j P) (prior X c j) := by
  have drawn : Draw (h.rel 0)
      (ResponseSamplerLocal.map (draw p k cost₀) (SourceCoinsEarlier.z I f n i₀)) 1
      (randomTape X c j) :=
    random (SourceCoinsEarlier.z I f n i₀) mix (HonestSuffixCoins.law p k _ fit)
  have eq (coin : coins) : Live (h.rel 0) (h.rel begin₀) id (step X c j P coin)
      (begin₀*P.block) (compiled X c j coin) :=
    RecorderConstructionFixed.live P A₀ n R₀ choose₀ active₀
      (selectedTape (normal₀ := normal₀) c j coin) D₀ projection h begin₀
      (earlier_bound (normal₀ := normal₀) c j)
  intro A B a b h
  rw [comparison]
  exact drawn.live (Q := step X c j P) (V := compiled X c j) (f := id) eq A B a b h

theorem bounded {a : Codec X.recorder.circuit (Lists X.recorder)} {B : ℕ}
    (safe : Safe P a A₀ R₀ n B) (fit : cost₀ ≤ k) :
    Bounded (run X c j P) (ticks X c j P) := by
  apply bounded_bind _ _ _ (bounded_map _ _ _ (HonestSuffixCoins.bounded _ _ _ fit))
  intro coin
  exact bounded_map _ _ _ (front safe choose₀ active₀
    (selectedTape (normal₀ := normal₀) c j coin) _
    (earlier_bound (normal₀ := normal₀) c j))

end

end OwfCommit.RecorderConstructionHistory
