import OwfCommit.Recording.Construction.Selection
import OwfCommit.Recording.Construction.Tail
import OwfCommit.Recording.Construction.Branch

/-! The live selected-row process passes its real continuation to the typed honest suffix. The public stop is fixed while the recording position remains random. -/
namespace OwfCommit.RecorderConstructionQuery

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

structure Engine (D k : ℕ) where
  coin : Plan (Bits (Nat.clog 2 (u₀+1))) D k
  body : Pick X → Body Q₀ D k
  step : ℕ
  last : Pick X → Finishers X cut D k
  finalTime : ℕ

variable {X cut} (E : Engine X cut D k)

def ticks := 1 + u₀ * E.step + E.finalTime

def prefixTable (p : Pick X) (q : Q₀) (y : Bits len₀) (s : Fin (u₀+1)) :=
  run (E.body p) E.step u₀ v₀ 0 s (OwfCommit.CHVIdealStrategy.targetFor cut y) q

def query (p : Pick X) (q : Q₀) (y : Bits len₀) :
    Plan (Option (Tape n (d n) × Q₀)) D k :=
  bind (padded E.coin (prefixTable E p q y)) (1 + u₀ * E.step) (suffix X cut (E.last p))

theorem span : 0 + (v₀ + u₀) = TreeSourceExtraction.labelWidth n (d n) := by
  rw [zero_add,Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt)]

structure Size : Prop where
  coin : Bounded E.coin 1
  body : ∀ p, Sized (E.body p) E.step u₀ len₀
  last : ∀ p q, Bounded (E.last p q) E.finalTime

variable (R : Relation X.recorder.circuit.memory D) (rows : RowFamily X)

structure Exact : Prop where
  coin : Fair E.coin
  zero : R 0 0
  mix : Mixtures R
  body : ∀ p, Implements (E.body p) E.step (rows p) R u₀ len₀
  last : ∀ p q, Live R R id (E.last p q) E.finalTime
    (honest C₀ ok₀ (selectedOffset X c j p) r₀ w₀ u₀ q)

variable {E c j R rows}

theorem Size.query_size (h : Size E) (p : Pick X) (q : Q₀) (y : Bits len₀) :
    Bounded (query E p q y) (ticks E) := by
  apply bounded_bind
  · exact padded_bounded _ h.coin _ fun s =>
      (h.body p).bounded _ _ _ (by omega) (span (cut := cut)) _ _ _
  · exact suffix_size X cut _ (h.last p)

theorem Exact.live (h : Exact c j E R rows) {contexts : ℕ} (ctx : PMF (Fin contexts))
    (v : (Schedule (normal := normal₀) c j ctx).Context) (p : Pick X) (q : Q₀) :
    Live R R id (query E p q (target (b := b) c j ctx v)) (ticks E)
      (runQueries X c j ctx rows cut v p q) := by
  let y := target (b := b) c j ctx v
  let V := fun s => branch (rows p) u₀ v₀ 0 s (OwfCommit.CHVIdealStrategy.targetFor cut y) q
  have ok (s) : Live R R id (prefixTable E p q y s) (u₀*E.step) (V s) :=
    (h.body p).live u₀ v₀ 0 (by omega) (span (cut := cut)) s _ q
  exact append_live E.coin h.mix h.zero h.coin (prefixTable E p q y) V ok
    (fun x => (⟨cut,x⟩ : Stop X)) (Q := suffix X cut (E.last p)) (W' := tail X c j p)
    rfl rfl (suffix_live X c j p cut (E.last p) (h.last p))

end

end OwfCommit.RecorderConstructionQuery
