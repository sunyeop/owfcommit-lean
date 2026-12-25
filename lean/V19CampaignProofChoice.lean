import V19CampaignProofPrefix
import V19CampaignProofEarlier

/-! The two selected positions and source are sampled before the ordinary prefix. An aborted prefix never initiates the selected conversation. -/
namespace OwfCommit.V19CampaignProofChoice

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

variable {D k s t : ℕ}
local notation "D₀" => (OwfCommit.V19HeavyCapturedCut.recording I f C₀ n normal₀
  X.recorder.ops X.recorder.initial X.recorder.base (W := X.recorder.W) c)

local notation "i₀" => V19MarkedDecomposition.componentCopies (V19Grid.schedule I.wire f) n c j
local notation "J₀" => V19SelectedSourceIH.jobs I.wire f n normal₀ i₀

local instance : Fintype (Pick X) := OwfCommit.V19CHVSourceInput.choiceFintype _ _ _

def prior :=
  route (OwfCommit.V19CHVSourceInput.earlierProgram I f C₀ n normal₀ X.recorder.ops
    X.recorder.initial X.recorder.base c i₀ (W := X.recorder.W))
    (Option.map fun q => (q.1,q.2.1))

def jobsAt (p : Pick X) : Option (Coord X) → Program (Option (Coord X)) (C₀).memory
  | none => Program.pure none _
  | some q => jobs (C := C₀) (V19Abort.rule I.wire f) n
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
    · simp only [OwfCommit.V19CHVSourceInput.jobsProgram,Function.comp_apply,
        Option.map_none,jobsAt,pull_constant,keepStart]
    · simp only [OwfCommit.V19CHVSourceInput.jobsProgram,Function.comp_apply,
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
  | some p => V19ResponderProofLocal.map (bind P s (work X B p)) (Option.map (Prod.mk p))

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
    | none => exact V19ResponderProofLink.none_live zr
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

end OwfCommit.V19CampaignProofChoice
