import OwfCommit.Recording.Construction.Prefix
import OwfCommit.Recording.Construction.Earlier

/-! The two selected positions and source are sampled before the ordinary prefix. An aborted prefix never initiates the selected conversation. -/
namespace OwfCommit.RecorderConstructionChoice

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

variable {D k s t : ℕ}
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f C₀ n normal₀
  X.recorder.ops X.recorder.initial X.recorder.base (W := X.recorder.W) c)

local notation "i₀" => MarkedDecomposition.componentCopies (ProtocolGrid.schedule I.wire f) n c j
local notation "J₀" => SelectedSourceIH.jobs I.wire f n normal₀ i₀

local instance : Fintype (Pick X) := OwfCommit.CHVSourceInput.choiceFintype _ _ _

def prior :=
  route (OwfCommit.CHVSourceInput.earlierProgram I f C₀ n normal₀ X.recorder.ops
    X.recorder.initial X.recorder.base c i₀ (W := X.recorder.W))
    (Option.map fun q => (q.1,q.2.1))

def jobsAt (p : Pick X) : Option (Coord X) → Program (Option (Coord X)) (C₀).memory
  | none => Program.pure none _
  | some q => jobs (C := C₀) (ExchangeGrammar.rule I.wire f) n
      ((J₀).take p.site.val) (copyStart I.wire f n i₀) (some q)

def withPick : Option (Pick X) → Program (Option (Start X)) (C₀).memory
  | none => Program.pure none _
  | some p => route ((prior X c j).continueWith (jobsAt X c j p)) (Option.map (Prod.mk p))

def picker : Program (Option (Pick X)) (C₀).memory :=
  Program.draw (sampleChoice _ _ _) _

theorem begin_pull (E : Option (Start X) → Operator (C₀).memory) :
    pull (beginRun X c j) E =
      pull ((picker X).continueWith (withPick X c j)) E := by
  rw [beginRun,pull_route,selectedProgram,choosingProgram,pull_continueWith,
    picker,pull_continueWith]
  apply congrArg (pull _)
  funext o
  cases o with
  | none =>
    rw [withPick,pull_constant,pull_constant]
    rfl
  | some p =>
    rw [withPick,pull_route,pull_map,prepareProgram,pull_continueWith,
      pull_continueWith,prior,pull_route]
    apply congrArg (pull _)
    funext q
    rcases q with _ | ⟨t,u,m⟩
    · simp only [OwfCommit.CHVSourceInput.jobsProgram,Function.comp_apply,
        Option.map_none,jobsAt,pull_constant,keepStart]
    · simp only [OwfCommit.CHVSourceInput.jobsProgram,Function.comp_apply,
        Option.map_some,jobsAt,pull_map]
      apply congrArg (pull _)
      funext r
      rcases r with _ | ⟨_,_⟩ <;> rfl

abbrev Work (D k : ℕ) := Pick X → Coord X → Plan (Option (Coord X)) D k

def work (B : Work X D k) (p : Pick X) (q : Option (Coord X)) :=
  q.elim (constant none) (B p)

def setup (P : Plan (Option (Coord X)) D k) (s : ℕ) (B : Work X D k) :
    Option (Pick X) → Plan (Option (Start X)) D k
  | none => constant none
  | some p => ResponseSamplerLocal.map (bind P s (work X B p)) (Option.map (Prod.mk p))

def first (U : Plan (Option (Pick X)) D k) (P : Plan (Option (Coord X)) D k) (s : ℕ)
    (B : Work X D k) := bind U 4 (setup X P s B)

variable {U : Plan (Option (Pick X)) D k} {P : Plan (Option (Coord X)) D k}
    {B : Work X D k} {R S : Relation X.recorder.circuit.memory D}

theorem live (coins : Draw R U 4 (picker X))
    (prev : Live R S id P s (prior X c j))
    (pre : ∀ p q, Live S S id (B p q) t (jobsAt X c j p (some q)))
    (zr : R 0 0) (zs : S 0 0) :
    Live R S id (first X U P s B) (4+(s+t)) (beginRun X c j) := by
  have go (p) : Live R S id (setup X P s B p) (s+t) (withPick X c j p) := by
    cases p with
    | none => exact ResponseSamplerLink.none_live zr
    | some p =>
      have basic := prev.bind (V := jobsAt X c j p) (Q := work X B p) rfl rfl (pre p)
      exact basic.change zs (Option.map (Prod.mk p)) (Option.map (Prod.mk p))
        rfl rfl (fun _ => rfl)
  intro E F a b h
  rw [begin_pull]
  exact coins.live (Q := setup X P s B) (V := withPick X c j) (f := id) go E F a b h

theorem bounded (coins : Bounded U 4) (prev : Bounded P s)
    (pre : ∀ p q, Bounded (B p q) t) :
    Bounded (first X U P s B) (4+(s+t)) := by
  apply bounded_bind _ _ _ coins
  rintro (_|p)
  · exact bounded_constant _ _
  · rw [setup]
    apply bounded_map
    apply bounded_bind _ _ _ prev
    rintro (_|q)
    · exact bounded_constant _ _
    · exact pre p q

end

end OwfCommit.RecorderConstructionChoice
