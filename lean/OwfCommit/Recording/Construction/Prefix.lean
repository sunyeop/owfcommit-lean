import OwfCommit.Recording.Construction.Draw

/-! Discard recorder metadata only after proving that both projected continuations have the same pullback on the reached quantum register. -/
namespace OwfCommit.RecorderConstructionPrefix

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

abbrev Start := Pick X × Coord X
abbrev Completed := Pick X × Tape n (d n) × Coord X

def keepStart : Option (Pick X × Option (RowData D₀)) → Option (Start X)
  | some (p,some (h,u,_)) => some (p,h,u)
  | _ => none

def beginRun := route (selectedProgram X c j) (keepStart X c)

def completed : Frame X c → Completed X := fun (p,_,z) => (p,z)

abbrev RowPlan (D k : ℕ) :=
  Pick X → Coord X → Plan (Option (Tape n (d n) × Coord X)) D k

def ask (P : RowPlan X D k) : Option (Start X) → Plan (Option (Completed X)) D k
  | none => constant none
  | some (p,q) => ResponseSamplerLocal.map (P p q) (Option.map (Prod.mk p))

def prefixPlan (setup : Plan (Option (Start X)) D k) (s : ℕ) (P : RowPlan X D k) :=
  bind setup s (ask X P)

variable {R S : Relation X.recorder.circuit.memory D} {contexts : ℕ} (ctx : PMF (Fin contexts))
    (K : Queries X c j ctx) (v : (Schedule (normal := normal₀) c j ctx).Context)

def readPrefix := route (prefixProgram X c j ctx K v) (Option.map (completed X c))

def queryRun : Option (Start X) → Program (Option (Completed X)) (C₀).memory
  | none => Program.pure none _
  | some (p,q) => route (K v p q) (Option.map (Prod.mk p))

theorem prefix_pull (A : Option (Completed X) → Operator (C₀).memory) :
    pull (readPrefix X c j ctx K v) A =
      pull ((beginRun X c j).continueWith (queryRun X c j ctx K v)) A := by
  rw [readPrefix,pull_route,prefixProgram,pull_continueWith,pull_continueWith,beginRun,pull_route]
  apply congrArg (pull _)
  funext o
  rcases o with _|⟨p,_|⟨h,u,z⟩⟩
  · simp only [Function.comp_apply,keepStart,queryRun,pull_constant,Option.map_none]
  · simp only [Function.comp_apply,keepStart,queryRun,pull_constant,Option.map_none]
  · change pull (route (K v p (h,u)) (Option.map fun out => (p,z,out))) _ = _
    rw [pull_route]
    simp only [Function.comp_apply,keepStart,queryRun,pull_route]
    apply congrArg (pull _)
    funext a
    cases a <;> rfl

theorem prefix_live {setup : Plan (Option (Start X)) D k} {P : RowPlan X D k}
    (first : Live R S id setup s (beginRun X c j))
    (askRows : ∀ p q, Live S S id (P p q) t (K v p q)) (zero : S 0 0) :
    Live R S id (prefixPlan X setup s P) (s+t) (readPrefix X c j ctx K v) := by
  have suffix (x : Start X) : Live S S id (ask X P (some x)) t (queryRun X c j ctx K v (some x)) := by
    obtain ⟨p,q⟩ := x
    exact (askRows p q).change zero (Option.map (Prod.mk p)) (Option.map (Prod.mk p))
      rfl rfl (fun _ => rfl)
  intro A B az bz h
  rw [prefix_pull]
  exact first.bind (Q := ask X P) (V := queryRun X c j ctx K v) rfl rfl suffix A B az bz h

theorem prefix_size {setup : Plan (Option (Start X)) D k} {P : RowPlan X D k}
    (first : Bounded setup s) (rows : ∀ p q, Bounded (P p q) t) :
    Bounded (prefixPlan X setup s P) (s+t) := by
  apply bounded_bind _ _ _ first
  rintro (_|⟨p,q⟩)
  · exact bounded_constant _ _
  · exact rows p q

end

end OwfCommit.RecorderConstructionPrefix
