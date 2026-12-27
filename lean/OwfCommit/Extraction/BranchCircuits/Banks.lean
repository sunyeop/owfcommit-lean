import OwfCommit.Recording.Controller.Adapt
import OwfCommit.Recording.Construction.Selection
import OwfCommit.Extraction.PivotCircuit.BanksInstalled

/-! Keep the two recorded banks fixed while the sender runs. The
last lemma lifts an entire measured query onto a common workspace. -/
namespace OwfCommit.BranchCircuitBanks

open Matrix ClassicalInteraction NativeSenderOpening PublicHashKey
open CHVWireOracle (selectedOffset Coordinate)
open RecorderConstructionNode (Row action)
open RecorderControllerSetup (installed rel inner outer used)
open HeavyHistoryWorkspace (onData)
open RecorderControllerNative (slice)
open HeavyParentInstrument (Program)
open RecorderConstructionDraw (Mixtures)
open ResponseSamplerLink (Live)
open EffectBound (pull)
open CHVPrefixExecution (Pick Coord)
open MeasuredProgramPlan (Plan Bounded eval)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.HeavyPublicRecorder.trialPred
  OwfCommit.HeavyPublicRecorder.stopPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "T" => (OwfCommit.HeavyPublicRecorder.stopPred I f n a + 1)
local notation "W₀" => (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Bank" => HeavyBankSize.capacity I f n T
local notation "X" => ((G.setup b).input b).native
local notation "Q" => installed G b
local notation "J" => outer G b
local notation "L" => G.trial none
local notation "sender₀" => (G.setup b).sender.circuit
local notation "rule₀" => (ExchangeGrammar.rule I.wire f).valid n

local notation "pad" => (LinearMap.id : Operator G.circuit.memory →ₗ[ℂ] Operator G.circuit.memory)

open RecorderControllerRetain (outer_send inner_send)
open RecorderControllerAdapt (Preserves)

variable (stage : ℕ)

abbrev related := rel G b pad stage

local notation "R" => related G b stage

theorem zero : R 0 0 := RecorderControllerSetup.zero G b pad stage

theorem mix : Mixtures R := by
  intro Z inst μ U V h₀
  exact RecorderConstructionSelection.preserved J Bank G.sourceRef (used G b stage) (inner G pad) μ U V h₀

theorem send {D k : ℕ} (project : Operator D →ₗ[ℂ] Operator G.circuit.memory)
    (j : ℕ) (t : Transcript) (u : G.circuit.Control)
    (P : Plan (Option (Message × G.circuit.Control)) D k)
    (ok : Live (fun A B => A = project B) (fun A B => A = project B) id P 1
      (Program.send (G.circuit.send j t u))) :
    Live (rel G b project stage) (rel G b project stage) id P 1
      (Program.send ((Q).circuit.send j t u)) :=
  outer_send J Bank G.sourceRef (used G b stage) (inner G project)
    ((G.setup b).sender.circuit.send j t u) P (map_zero _)
    (inner_send L W₀ G.rootRef project (G.circuit.send j t u) P (map_zero _) ok)

theorem widen {D k t : ℕ} {α : Type} (e : Fin G.circuit.memory ↪ Fin D)
    {P : Plan (Option α) G.circuit.memory k} {U : Plan (Option α) D k}
    {V : Program (Option α) (Q).circuit.memory}
    (small : Preserves e P U t) (ok : Live R R id P t V) :
    Live (rel G b (slice e) stage) (rel G b (slice e) stage) id U t V := by
  intro A B a b₀ match₀
  change R (pull V A) ((eval U t [] B).submatrix e e)
  rw [small B]
  exact ok A _ a (by rw [b₀]; rfl) match₀

end
end OwfCommit.BranchCircuitBanks
