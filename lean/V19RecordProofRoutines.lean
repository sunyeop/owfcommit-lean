import V19RecordProofSetup
import V19MotionProofNative
import V19FreshProofRead

/-! A driver made of the actual measured stop, ordinary native send and
fresh-root routines. All three durations are fixed before running a plan. -/
namespace OwfCommit.V19RecordProofNative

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

def slice {d D : ℕ} (e : Fin d ↪ Fin D) : Operator D →ₗ[ℂ] Operator d where
  toFun A := A.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Routines (p k s l r : ℕ) where
  stopBits : ℕ
  power : 2^stopBits = W
  fit : stopBits ≤ k
  source : ℕ → Transcript → Ctrl → Copy → Build (Q).T (Q).padded (Q).estimates Seeds p k
  source_fit : ∀ j t u i, (source j t u i).Fits
  duration : ∀ j t u i, (source j t u i).script.time = s
  estimate : ℕ → Transcript → Message → Ctrl → Copy → Run E (2^p) k l
  repair : ℕ → Transcript → Message → Ctrl → Copy → E → Run (Option (Bits (F.width n))) (2^p) k r

structure Pieces (p k s m l r : ℕ) extends Routines G b p k s l r where
  ordinary : ℕ → Transcript → Ctrl → Run (Option (Message × Ctrl)) (2^p) k m

variable {p k s m l r : ℕ} (P : Pieces G b p k s m l r)

def stages : Stages Q (2^p) k where
  captureTime := s
  sendTime := m
  postTime := 1 + (W * (l+r) + l)
  pre j t ctrl i := (P.source j t ctrl i).script.plan
  send j t ctrl := (P.ordinary j t ctrl).plan
  after j t w ctrl i :=
    (V19FreshProofRead.live (F := F) (n := n) («W» := W) (w := P.stopBits)
      («E» := E) (p := p) (k := k) (l := l) (r := r) P.power P.fit
      (P.estimate j t w ctrl i) (P.repair j t w ctrl i)).plan

theorem capture_bound (c : Fin ((S).componentsPred n+1))
    (j : ℕ) (t : Transcript) (u : Ctrl) (v : Lists Q) :
    Bounded ((driver Q c (stages G b P)).capture j t u v) s := by
  apply V19RecordProofPlan.capture_bounded
  intro i _
  exact Eq.mp (congrArg (Bounded (P.source j t u i).script.plan) (P.duration j t u i))
    ((P.source j t u i).bounded (P.source_fit j t u i))

theorem post_bound (c : Fin ((S).componentsPred n+1))
    (j : ℕ) (t : Transcript) (w : Message) (u : Ctrl) (v : Lists Q) :
    Bounded ((driver Q c (stages G b P)).post j t w u v) (1+(W*(l+r)+l)) := by
  apply V19RecordProofPlan.postSend_bounded
  intro i _
  exact (V19FreshProofRead.live (F := F) (n := n) («W» := W) (w := P.stopBits)
      («E» := E) (p := p) (k := k) (l := l) (r := r) P.power P.fit
    (P.estimate j t w u i) (P.repair j t w u i)).bound

local instance : Fintype (X).Outcome := (X).finiteOutcome
local instance : Fintype (X).Estimate := (X).finiteEstimate

abbrev trial (i : Copy) (t : Transcript) (u : Ctrl) :=
  V19HeavySharedRecorder.instrument I f (X).circuit n h (X).factory
    (OwfCommit.V19PublicModel.positive I f h) (X).reflects sign (X).blank W i t u

abbrev slot (i : Copy) (t : Transcript) (u : Ctrl) :=
  V19HeavyCyclicOperations.single I f (X).circuit n b (trial G b i t u) ((X).repair i t u)

variable (e : Fin G.circuit.memory ↪ Fin (2^p))

local notation "enc" => V19RecordProofSetup.inner G (slice e)
local notation "mode" => V19CommonPhysicalRoot.select I f G.circuit n
local notation "eta" => V19PublicRepairSchedule.η (G.precision b) / 2

structure Operational (R : Routines G b p k s l r) (c : Fin ((S).componentsPred n+1)) : Prop where
  estimate : ∀ j, j < H → ∀ t u i, sourceSite (I := I) (f := f) (normal := h) c j = some i →
    ∀ B, enc (eval (R.source j t u i).estimate (R.source j t u i).estimateTime [] B) =
      ipull ((X).estimate i t u) (fun y => enc (B y))
  operation : ∀ j, j < H → ∀ t u i, sourceSite (I := I) (f := f) (normal := h) c j = some i →
    ∀ a z g B, enc (eval ((R.source j t u i).operation a z g) (R.source j t u i).operationTime [] B) =
      localPull (trial G b i t u) ((slot G b i t u).read z g) ((X).repair i t u a z g) (fun y => enc (B y))
  root : ∀ j, j < H → ∀ t w u i, rootSite (I := I) (f := f) c j = some i →
    Exact e (R.estimate j t w u i).plan l (G.estimate b (mode i t w u) ())
  repair : ∀ j, j < H → ∀ t w u i, rootSite (I := I) (f := f) c j = some i →
    ∀ y, RecordMatch (G.trial (mode i t w u)) (G.estimate b (mode i t w u)) (G.raw b) eta
      (G.precision b) y e (R.repair j t w u i y)

structure Correct (c : Fin ((S).componentsPred n+1)) : Prop
    extends Operational G b e P.toRoutines c where
  ordinary : ∀ j, j < H → ∀ t u,
    Live (fun A B => A = (slice e) B) (fun A B => A = (slice e) B) id
      (P.ordinary j t u).plan m (Program.send (G.circuit.send j t u))

end
end OwfCommit.V19RecordProofNative
