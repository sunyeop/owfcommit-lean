import OwfCommit.Recording.Controller.History
import OwfCommit.Recording.ResponseSampler.Reach

/-! Lift the public prefix witnesses through both physical layouts. -/
namespace OwfCommit.RecorderControllerRestricted

open RecorderControllerNative (Routines Pieces slice trial slot stages)
open HeavyPrefixWorkspace (tree)
open CommonPhysicalRoot (masks tree_lift masks_lift)
open RecorderControllerRetain (inner_send outer_send)
open RootCircuitScheduled (factory_exact)
open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening HeavyWorkspaceSender
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerLink
open PublicHashKey RecorderControllerErase RecorderControllerDriver RecorderControllerSetup
open HeavyParentInstrument ResponseSamplerDriver
open RepairOperation (Build Exact localPull ipull)
open TrialSubspace (Run)
open RootCircuitRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "W" => (installed G b).W
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Copy" => Fin ((S).copies.count n)
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n
local notation "E" => RootTerminalEstimate.Label (G.precision b)
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Ctrl" => G.circuit.Control

variable {p k s m l r : ℕ} (P : Pieces G b p k s m l r)
variable (e : Fin G.circuit.memory ↪ Fin (2^p))
local notation "enc" => RecorderControllerSetup.inner G (slice e)


local instance : Fintype (X).Outcome := (X).finiteOutcome
local instance : Fintype (X).Estimate := (X).finiteEstimate

local notation "J" => outer G b
local notation "L" => G.trial none
local notation "Bank" => HeavyBankSize.capacity I f n (Q).T
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "sender" => ((G.setup b).sender)

attribute [local irreducible] ProtocolGrid.schedule tree masks ExchangeGrammar.rule
  RepairOperation.ipull MeasuredProgramPlan.eval RootCircuitRead.live


def complete (c : Fin ((S).componentsPred n+1)) (valid : Operational G b e P.toRoutines c)
    (ordinary : ∀ j, j < H → ∀ t u, Live (fun A B => A = slice e B)
      (fun A B => A = slice e B) id (P.ordinary j t u).plan m
      (Program.send (G.circuit.send j t u)))
    (reports : ∀ j, j < H → ∀ t u (v : List (Bits k)) y, v.length = m →
      (P.ordinary j t u).plan.output v = some y → ∃ o, (G.circuit.send j t u).report o = some y) :
    ResponseSamplerReach.Ready (driver Q c (stages G b P)) (data Q c)
      (projected Q c) S n R H where
  rel := rel G b (slice e)
  zero := zero G b (slice e)
  weaken j A B _ := weaken G b (slice e) j A B
  post := RecorderControllerErase.post Q c
  installed := post_eq Q c
  capture j hj t u v reached :=
    RecorderControllerPlan.capture_live Q c j t u v _
      (fun _ A B => weaken G b (slice e) j A B) (zero G b (slice e) _)
      (fun i hi => pre G b P e c valid j hj t u i hi
        (show (t,u) ∈ tree G.circuit S n R j from (trees G b j) ▸ reached))
  send j hj t u :=
    outer_send J Bank G.sourceRef (used G b (j+1)) enc
      ((sender).circuit.send j t u) (P.ordinary j t u).plan (map_zero _)
      (inner_send L W G.rootRef (slice e) (G.circuit.send j t u)
        (P.ordinary j t u).plan (map_zero _) (ordinary j hj t u))
  after j hj t w u v reached :=
    RecorderControllerPlan.postSend_live Q c j (fun _ _ _ _ _ => rfl) t w u v _
      (fun _ _ _ x => x)
      (fun i hi => after G b P e c valid j hj t w u i hi
        (show (t,w,u) ∈ masks G.circuit S n R j from (packets G b j) ▸ reached))
  reported := reports

end
end OwfCommit.RecorderControllerRestricted
