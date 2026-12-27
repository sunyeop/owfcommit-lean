import OwfCommit.Recording.Construction.Prefix

/-! At the selected site the ready operation depends on the completed wire, its control, and the public record. Earlier recorder metadata does not enter the operation. -/
namespace OwfCommit.RecorderConstructionTag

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

def report : Option (Completed X) → Program (Option (Bits n)) (C₀).memory
  | none => Program.pure none _
  | some (p,τ,q) => route (CHVDecodedOracle.program X c j ctx v p τ (D₀).initial (some q))
      (Option.map Prod.fst)

theorem forget (z : Option (Frame X c)) :
    route (terminal X c j ctx v z) (Option.map Prod.fst) =
      report X c j ctx v (z.map (completed X c)) := by
  rcases z with _ | ⟨p,m,τ,q⟩ <;> rfl

theorem tag_pull (A : Option (Bits n) → Operator (C₀).memory) :
    pull (atTag X c j ctx K v) A =
      pull ((readPrefix X c j ctx K v).continueWith (report X c j ctx v)) A := by
  change pull (route ((prefixProgram X c j ctx K v).continueWith (terminal X c j ctx v))
    (Option.map Prod.fst)) A = _
  rw [pull_route,pull_continueWith,pull_continueWith,readPrefix,pull_route]
  apply congrArg (pull _)
  funext z
  exact congrArg (fun P => pull P A) (forget X c j ctx v z)

abbrev Terminal (D k : ℕ) := Completed X → Plan (Option (Bits n)) D k

def check (E : Terminal X D k) (z : Option (Completed X)) := z.elim (constant none) E

def tagged (P : Plan (Option (Completed X)) D k) (s : ℕ) (E : Terminal X D k) :=
  bind P s (check X E)

variable {R S : Relation X.recorder.circuit.memory D}
  {P : Plan (Option (Completed X)) D k} {E : Terminal X D k}

theorem tagged_final (pre : Live R S id P s (readPrefix X c j ctx K v))
    (finish : ∀ z, Final S (E z) t (report X c j ctx v (some z))) :
    Final R (tagged X P s E) (s+t) (atTag X c j ctx K v) := by
  intro test a
  rw [tag_pull]
  exact pre.read (V := report X c j ctx v) (Q' := check X E) rfl rfl finish test a

theorem tagged_size (pre : Bounded P s) (finish : ∀ z, Bounded (E z) t) :
    Bounded (tagged X P s E) (s+t) := by
  apply bounded_bind _ _ _ pre
  rintro (_|z)
  · exact bounded_constant _ _
  · exact finish z

end

end OwfCommit.RecorderConstructionTag
