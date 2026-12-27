import OwfCommit.Recording.Construction.Query
import OwfCommit.Extraction.BranchCircuits.Local

/-! One concrete engine needs only the selected site's bounded input.
A position-independent budget covers every row that can be reported.
The remaining honest suffix has its ordinary unrestricted send bound. -/
namespace OwfCommit.BranchCircuitEngine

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
open CHVQueryStrategy (Stop tail)
open CHVWireOracle (selectedOffset honest)
open RecorderConstructionNode (Row History)
open RecorderConstructionDraw (Mixtures Fair)
open ResponseSamplerLink (Final)
open EffectBound (RowFamily runQueries rowsAtDepth)
open CHVQueryExecution (finish appendTail)
open ResponseSamplerLocal (map)
open private OwfCommit.CHVQueryStrategy.attachTail from OwfCommit.Extraction.CHV.QueryStrategy
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
open RecorderConstructionTail (Prefix Finishers suffix suffix_live suffix_size)
open RecorderConstructionSelection (padded padded_bounded append_live)
open RecorderConstructionBranch (Body Implements Sized run)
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

variable (p : Pick X) (cut : Fin (TreeSourceExtraction.pivots n (d n) + 1)) {D k : ℕ}
local notation "u₀" => cut.val
local notation "r₀" => (m₀-cut.val)
local notation "v₀" => (w₀+r₀)


open RecorderConstructionQuery (Engine ticks prefixTable query)
open BranchCircuitLocal (Covers)

variable {X cut} (E : Engine X cut D k)
    (R : Relation X.recorder.circuit.memory D) (rows : RowFamily X)
    (cost : Coord X → ℕ) (z charge : ℕ)

structure Valid : Prop where
  coin : Bounded E.coin 1
  fair : Fair E.coin
  zero : R 0 0
  mix : Mixtures R
  body : Covers cost R (rows p) (E.body p) E.step u₀ v₀ 0 z charge
  last : ∀ q, Bounded (E.last p q) E.finalTime ∧ Live R R id (E.last p q) E.finalTime
    (honest C₀ ok₀ (selectedOffset X c j p) r₀ w₀ u₀ q)

variable {c j p E R rows cost z charge}

theorem Valid.bound (H : Valid c j p E R rows cost z charge) (q : Q₀) (y : Bits len₀)
    (room : cost q + u₀*charge ≤ z) :
    Bounded (query E p q y) (ticks E) := by
  apply bounded_bind
  · exact padded_bounded _ H.coin _ fun s =>
      (H.body.run u₀ v₀ 0 s (OwfCommit.CHVIdealStrategy.targetFor cut y) q room).1
  · exact suffix_size X cut _ (fun a => (H.last a).1)

theorem Valid.live (H : Valid c j p E R rows cost z charge) {contexts : ℕ} (ctx : PMF (Fin contexts))
    (v : (Schedule (normal := normal₀) c j ctx).Context) (q : Q₀)
    (room : cost q + u₀*charge ≤ z) :
    Live R R id (query E p q (target (b := b) c j ctx v)) (ticks E)
      (runQueries X c j ctx rows cut v p q) := by
  let y := target (b := b) c j ctx v
  let V := fun s => branch (rows p) u₀ v₀ 0 s (OwfCommit.CHVIdealStrategy.targetFor cut y) q
  have ok (s) : Live R R id (prefixTable E p q y s) (u₀*E.step) (V s) :=
    (H.body.run u₀ v₀ 0 s _ q room).2
  exact append_live E.coin H.mix H.zero H.fair (prefixTable E p q y) V ok
    (fun x => (⟨cut,x⟩ : Stop X)) (Q := suffix X cut (E.last p)) (W' := tail X c j p)
    rfl rfl (suffix_live X c j p cut (E.last p) (fun a => (H.last a).2))

end
end OwfCommit.BranchCircuitEngine
