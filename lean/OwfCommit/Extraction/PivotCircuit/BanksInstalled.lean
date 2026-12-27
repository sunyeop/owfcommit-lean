import OwfCommit.Extraction.PivotCircuit.BanksAction

/-! The source recorder is a second retained bank outside the sender's
root bank. Only the source bank needs a fresh-subspace restriction. -/
namespace OwfCommit.PivotCircuitBanksInstalled

open Matrix ClassicalInteraction NativeSenderOpening PublicHashKey
open CHVWireOracle (selectedOffset Coordinate)
open RecorderConstructionNode (Row action)
open RecorderControllerSetup (installed rel inner outer used)
open HeavyHistoryWorkspace (onData)
open PivotCircuitBanksAction (nodes pull_full inner_live outer_live)
open ResponseSamplerLink (Live)
open EffectBound (pull)
open CHVPrefixExecution (Pick)
open MeasuredProgramPlan (Plan)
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
local notation "W" => (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Bank" => HeavyBankSize.capacity I f n T
local notation "X" => ((G.setup b).input b).native
local notation "Q" => installed G b
local notation "J" => outer G b
local notation "L" => G.trial none
local notation "C" => (G.setup b).sender.circuit
local notation "live" => (ExchangeGrammar.rule I.wire f).valid n

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cfg : CHVDiscreteCut.Parameters) (r : ℕ) (hr : 0 < r)
  (pick : CHVPrefixExecution.Pick (((G.setup b).input b).native))
  (pos w : ℕ) (q : Coordinate G.circuit) (use : Bool) (y : Bits (w+1))

local notation "off" => selectedOffset X c j pick
local notation "coin" => RowSynthesisRows.coin cfg h
local notation "actual" => action (RowSynthesisRows.rows X c j cfg r hr pick) pos w q use y
local notation "bare" => action (nodes G.circuit live off coin r hr) pos w q use y
local notation "data₀" => onData L W G.rootRef
local notation "data₁" => onData J Bank G.sourceRef

def expand (B : Operator G.circuit.memory) : Operator (Q).circuit.memory :=
  data₁ (data₀ B)

theorem pull_expand (B : Option (Row (Coordinate G.circuit) w) → Operator G.circuit.memory)
    (hb : B none = 0) :
    pull actual (fun x => expand G b (B x)) = expand G b (pull bare B) := by
  have small := pull_full G.circuit L W G.rootRef G.rootReference live off pos w q
    coin r hr use y B hb
  have big := pull_full C J Bank G.sourceRef G.sourceReference live off pos w q
    coin r hr use y (fun x => data₀ (B x)) ((congrArg data₀ hb).trans (map_zero _))
  exact big.trans (congrArg data₁ small)

theorem transfer {D k t : ℕ}
    (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory) (step : ℕ)
    (plan : Plan (Option (Row (Coordinate G.circuit) w)) D k)
    (ok : Live (fun A B => A = pad B) (fun A B => A = pad B) id plan t bare) :
    Live (rel G b pad step) (rel G b pad step) id plan t actual :=
  outer_live (used G b step) C J Bank G.sourceRef G.sourceReference live off pos w q
    coin r hr use y (inner G pad) plan
    (inner_live G.circuit L W G.rootRef G.rootReference live off pos w q coin r hr use y pad plan ok)

end
end OwfCommit.PivotCircuitBanksInstalled
