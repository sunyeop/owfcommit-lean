import V19RecordProofReached

/-! Lift the public prefix witnesses through both physical layouts. -/
namespace OwfCommit.V19RecordProofRestricted

open V19RecordProofNative (Routines Pieces slice trial slot stages)
open V19HeavyPrefixWorkspace (tree)
open V19CommonPhysicalRoot (masks tree_lift masks_lift)
open V19RecordProofRetain (inner_send outer_send)
open V19FreshProofScheduled (factory_exact)
open Matrix ClassicalInteraction V19RetainedWorkspace V19HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening V19HeavyWorkspaceSender
open V19FlowProofPlan V19ResponderProofLink V19RecordProofLink
open V19PublicKey V19RecordProofErase V19RecordProofDriver V19RecordProofSetup
open V19HeavyParentInstrument V19ResponderProofDriver
open V19MotionProof (Build Exact localPull ipull)
open V19GaugeProof (Run)
open V19FreshProofRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19PublicModel.positive from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "W" => (installed G b).W
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Copy" => Fin ((S).copies.count n)
local notation "H" => (V19PublicTheorem.protocol I.wire f).rounds n
local notation "E" => V19RootTerminalEstimate.Label (G.precision b)
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b
local notation "Ctrl" => G.circuit.Control

variable {p k s m l r : ℕ} (P : Pieces G b p k s m l r)
variable (e : Fin G.circuit.memory ↪ Fin (2^p))
local notation "enc" => V19RecordProofSetup.inner G (slice e)


local instance : Fintype (G.setup b).sender.Outcome := (G.setup b).sender.finiteOutcome
local instance : Fintype (G.setup b).sender.Estimate := (G.setup b).sender.finiteEstimate

local notation "J" => outer G b
local notation "L" => G.trial none
local notation "Bank" => V19HeavyBankSize.capacity I f n (Q).T
local notation "R" => V19Abort.rule I.wire f
local notation "sender" => ((G.setup b).sender)

attribute [local irreducible] V19Grid.schedule tree masks V19Abort.rule
  V19MotionProof.ipull V19FlowProofPlan.eval V19FreshProofRead.live


theorem trees (j : ℕ) : tree (Q).circuit S n R j = tree G.circuit S n R j :=
  (tree_lift (sender).circuit (retainedLayout J Bank G.sourceRef)
    (Layout.product (sender).circuit.output (retainedCount J Bank G.sourceRef))
    (retainedBlank J Bank G.sourceRef G.sourceReference) S n R j).trans
    (tree_lift G.circuit (retainedLayout L W G.rootRef)
      (Layout.product G.circuit.output (retainedCount L W G.rootRef))
      (retainedBlank L W G.rootRef G.rootReference) S n R j)

theorem packets (j : ℕ) : masks (Q).circuit S n R j = masks G.circuit S n R j :=
  (masks_lift (sender).circuit (retainedLayout J Bank G.sourceRef)
    (Layout.product (sender).circuit.output (retainedCount J Bank G.sourceRef))
    (retainedBlank J Bank G.sourceRef G.sourceReference) S n R j).trans
    (masks_lift G.circuit (retainedLayout L W G.rootRef)
      (Layout.product G.circuit.output (retainedCount L W G.rootRef))
      (retainedBlank L W G.rootRef G.rootReference) S n R j)

theorem after (c : Fin ((S).componentsPred n+1)) (valid : Operational G b e P.toRoutines c)
    (j : ℕ) (hj : j < H) (t : Transcript) (w : Message) (u : Ctrl) (i : Copy)
    (hi : rootSite (I := I) (f := f) c j = some i)
    (reached : (t,w,u) ∈ masks G.circuit S n R j) :
    Match (rel G b (slice e) (j+1)) (rel G b (slice e) (j+1))
      (fun y => V19RecorderInstrument.priorSlots (F := F) (n := n) some y)
      ((stages G b P).after j t w u i) ((stages G b P).postTime)
      (V19RecordProofPlan.root Q i t w u) :=
  V19RecordProofRetain.root J Bank G.sourceRef (used G b (j+1)) enc
    ((sender).factory i t w u) W
    (fun z => V19RecorderInstrument.priorSlots (F := F) (n := n) some z)
    ((stages G b P).after j t w u i) fun B =>
      factory_exact G b i t w u («W» := W) (w := P.stopBits) (p := p) (k := k) (l := l) (r := r)
        P.power P.fit (P.estimate j t w u i) (P.repair j t w u i) le_rfl e
        (valid.root j hj t w u i hi reached) (valid.repair j hj t w u i hi reached) B

end
end OwfCommit.V19RecordProofRestricted
