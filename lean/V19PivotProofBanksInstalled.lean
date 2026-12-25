import V19PivotProofBanksAction

/-! The source recorder is a second retained bank outside the sender's
root bank. Only the source bank needs a fresh-subspace restriction. -/
namespace OwfCommit.V19PivotProofBanksInstalled

open Matrix ClassicalInteraction NativeSenderOpening V19PublicKey
open V19CHVWireOracle (selectedOffset Coordinate)
open V19CampaignProofNode (Row action)
open V19RecordProofSetup (installed rel inner outer used)
open V19HeavyHistoryWorkspace (onData)
open V19PivotProofBanksAction (nodes pull_full inner_live outer_live)
open V19ResponderProofLink (Live)
open V19PropagateProof (pull)
open V19CHVPrefixExecution (Pick)
open V19FlowProofPlan (Plan)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19HeavyPublicRecorder.trialPred
  OwfCommit.V19HeavyPublicRecorder.stopPred from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "T" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n a + 1)
local notation "W" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Bank" => V19HeavyBankSize.capacity I f n T
local notation "X" => ((G.setup b).input b).native
local notation "Q" => installed G b
local notation "J" => outer G b
local notation "L" => G.trial none
local notation "C" => (G.setup b).sender.circuit
local notation "live" => (V19Abort.rule I.wire f).valid n

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (cfg : V19CHVDiscreteCut.Parameters) (r : ℕ) (hr : 0 < r)
  (pick : V19CHVPrefixExecution.Pick (((G.setup b).input b).native))
  (pos w : ℕ) (q : Coordinate G.circuit) (use : Bool) (y : Bits (w+1))

local notation "off" => selectedOffset X c j pick
local notation "coin" => V19EmitProofRows.coin cfg h
local notation "actual" => action (V19EmitProofRows.rows X c j cfg r hr pick) pos w q use y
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
end OwfCommit.V19PivotProofBanksInstalled
