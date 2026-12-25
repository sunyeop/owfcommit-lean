import V19RecordProofPieces
import V19FreshProofScheduled

/-! Only syntactically reachable prefixes and reports require local
measurement identities. The native public-prefix trees are preserved
exactly by both retained-register lifts. -/
namespace OwfCommit.V19RecordProofRestricted

open V19RecordProofNative (Routines Pieces slice trial slot stages)
open V19HeavyPrefixWorkspace (tree)
open V19CommonPhysicalRoot (masks)
open private OwfCommit.V19RecordProofNative.restrict_match from V19RecordProofPieces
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


local instance : Fintype (X).Outcome := (X).finiteOutcome
local instance : Fintype (X).Estimate := (X).finiteEstimate

local notation "mode" => V19CommonPhysicalRoot.select I f G.circuit n
local notation "eta" => V19PublicRepairSchedule.η (G.precision b) / 2

structure Operational (R : Routines G b p k s l r) (c : Fin ((S).componentsPred n+1)) : Prop where
  estimate : ∀ j, j < H → ∀ t u i, sourceSite (I := I) (f := f) (normal := h) c j = some i →
    (t,u) ∈ tree G.circuit S n (V19Abort.rule I.wire f) j →
    ∀ B, enc (eval (R.source j t u i).estimate (R.source j t u i).estimateTime [] B) =
      ipull ((X).estimate i t u) (fun y => enc (B y))
  operation : ∀ j, j < H → ∀ t u i, sourceSite (I := I) (f := f) (normal := h) c j = some i →
    (t,u) ∈ tree G.circuit S n (V19Abort.rule I.wire f) j →
    ∀ a z g B, enc (eval ((R.source j t u i).operation a z g) (R.source j t u i).operationTime [] B) =
      localPull (trial G b i t u) ((slot G b i t u).read z g) ((X).repair i t u a z g) (fun y => enc (B y))
  root : ∀ j, j < H → ∀ t w u i, rootSite (I := I) (f := f) c j = some i →
    (t,w,u) ∈ masks G.circuit S n (V19Abort.rule I.wire f) j →
    Exact e (R.estimate j t w u i).plan l (G.estimate b (mode i t w u) ())
  repair : ∀ j, j < H → ∀ t w u i, rootSite (I := I) (f := f) c j = some i →
    (t,w,u) ∈ masks G.circuit S n (V19Abort.rule I.wire f) j →
    ∀ y, RecordMatch (G.trial (mode i t w u)) (G.estimate b (mode i t w u)) (G.raw b) eta
      (G.precision b) y e (R.repair j t w u i y)

attribute [local irreducible] V19Grid.schedule V19SourceInstrument.instrument
  V19RawSource.withoutHeavy V19MotionProof.ipull V19MotionProof.Restricts

theorem pre (c : Fin ((S).componentsPred n+1)) (valid : Operational G b e P.toRoutines c)
    (j : ℕ) (hj : j < H) (t : Transcript) (u : Ctrl) (i : Copy)
    (hi : sourceSite (I := I) (f := f) (normal := h) c j = some i)
    (reached : (t,u) ∈ tree G.circuit S n (V19Abort.rule I.wire f) j) :
    Match (rel G b (slice e) j) (rel G b (slice e) (j+1)) (fun y => y.2.2.2.isSome)
      (P.source j t u i).script.plan s (V19RecordProofPlan.source Q i t u) := by
  have law := V19MotionProof.active I f (X).circuit n h (X).reflects sign (X).factory (X).blank a b
    (X).estimates (X).ref (X).reference (X).estimate (X).repair i t u (p := p) (k := k)
    (P.source j t u i) enc (P.source_fit j t u i) (valid.estimate j hj t u i hi reached)
    (valid.operation j hj t u i hi reached) (used := used G b j) (room G b j hj)
  exact OwfCommit.V19RecordProofNative.restrict_match (outer G b) (V19HeavyBankSize.capacity I f n (Q).T)
    G.sourceRef (used G b j) (used G b j + (Q).T - 1) (used G b (j+1)) enc
    (V19RecordProofPlan.source Q i t u) (fun y => y.2.2.2.isSome) (P.source j t u i).script.plan
    (step G b j) (P.duration j t u i) law

end
end OwfCommit.V19RecordProofRestricted
