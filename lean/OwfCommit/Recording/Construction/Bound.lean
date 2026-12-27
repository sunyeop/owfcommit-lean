import OwfCommit.Recording.Construction.Tag
import OwfCommit.Recording.Construction.Support
import OwfCommit.Recording.ResponseSampler.Subset

/-! Every continuation needs to be bounded and exact only on outputs of the preceding plan. -/
namespace OwfCommit.RecorderConstructionBound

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
open RecorderConstructionTag (report tag_pull Terminal tagged check)
open ResponseSamplerSubset (Tracks)
open RecorderConstructionSupport (Output)
open ResponseSamplerLocal (bounded_bind_of_output)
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

variable {contexts : ℕ} (ctx : PMF (Fin contexts))
    (K : Queries X c j ctx) (v : (Schedule (normal := normal₀) c j ctx).Context)

variable {R S : Relation X.recorder.circuit.memory D}

theorem prefix_live {setup : Plan (Option (Start X)) D k} {P : RowPlan X D k}
    (first : Tracks R S id (fun x => Output setup s (some x)) setup s (beginRun X c j))
    (askRows : ∀ p q, Output setup s (some (p,q)) → Live S S id (P p q) t (K v p q)) (zero : S 0 0) :
    Live R S id (prefixPlan X setup s P) (s+t) (readPrefix X c j ctx K v) := by
  have suffix (x : Start X) (hx : Output setup s (some x)) :
      Tracks S S id (fun _ => True) (ask X P (some x)) t (queryRun X c j ctx K v (some x)) := by
    obtain ⟨p,q⟩ := x
    apply ResponseSamplerSubset.all
    exact (askRows p q hx).change zero (Option.map (Prod.mk p)) (Option.map (Prod.mk p))
      rfl rfl (fun _ => rfl)
  intro A B az bz h
  rw [prefix_pull]
  exact (first.bind (Q := ask X P) (V := queryRun X c j ctx K v) rfl rfl suffix).forget A B az bz h

theorem prefix_size {setup : Plan (Option (Start X)) D k} {P : RowPlan X D k}
    (first : Bounded setup s)
    (rows : ∀ p q, Output setup s (some (p,q)) → Bounded (P p q) t) :
    Bounded (prefixPlan X setup s P) (s+t) := by
  apply bounded_bind_of_output _ _ _ first
  intro a ha
  rcases eq : setup.output a with _|⟨p,q⟩
  · exact bounded_constant _ _
  · exact rows p q ⟨a,ha,eq⟩

variable {P : Plan (Option (Completed X)) D k} {E : Terminal X D k}

theorem tagged_final (pre : Tracks R S id (fun x => Output P s (some x)) P s (readPrefix X c j ctx K v))
    (finish : ∀ z, Output P s (some z) → Final S (E z) t (report X c j ctx v (some z))) :
    Final R (tagged X P s E) (s+t) (atTag X c j ctx K v) := by
  intro test a
  rw [tag_pull]
  exact pre.read (V := report X c j ctx v) (Q' := check X E) rfl rfl finish test a

theorem tagged_size (pre : Bounded P s)
    (finish : ∀ z, Output P s (some z) → Bounded (E z) t) :
    Bounded (tagged X P s E) (s+t) := by
  apply bounded_bind_of_output _ _ _ pre
  intro a ha
  rcases eq : P.output a with _|z
  · exact bounded_constant _ _
  · exact finish z ⟨a,ha,eq⟩

theorem outputs {setup : Plan (Option (Start X)) D k} {Q : RowPlan X D k}
    (p : Pick X) (τ : Tape n (d n)) (q : Coord X)
    (o : Output (prefixPlan X setup s Q) (s+t) (some (p,τ,q))) :
    ∃ u, Output setup s (some (p,u)) ∧ Output (Q p u) t (some (τ,q)) := by
  obtain ⟨l,hl,out⟩ := o
  change (ask X Q (setup.output (l.take s))).output (l.drop s) = _ at out
  have h₁ : (l.take s).length = s := by rw [List.length_take,hl,Nat.min_eq_left (by omega)]
  have h₂ : (l.drop s).length = t := by rw [List.length_drop,hl]; omega
  rcases eq : setup.output (l.take s) with _ | ⟨p',u⟩
  · rw [eq] at out
    cases out
  · rw [eq] at out
    change Option.map (Prod.mk p') ((Q p' u).output (l.drop s)) = _ at out
    rcases eq' : (Q p' u).output (l.drop s) with _ | ⟨τ',q'⟩
    · rw [eq'] at out
      cases out
    · rw [eq'] at out
      simp only [Option.map_some, Option.some.injEq,Prod.mk.injEq] at out
      rcases out with ⟨rfl,rfl,rfl⟩
      exact ⟨u,⟨_,h₁,eq⟩,⟨_,h₂,eq'⟩⟩

end

end OwfCommit.RecorderConstructionBound
