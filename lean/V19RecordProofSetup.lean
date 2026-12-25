import V19RecordProofDriver
import V19RecordProofRetain

/-! The actual two retained banks of the public recorder. The root bank is
traced out at every clock, while the source bank keeps the unused slots
blank. Each source uses at most its prescribed stopping range. -/
namespace OwfCommit.V19RecordProofSetup

open Matrix ClassicalInteraction V19RetainedWorkspace V19HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening V19HeavyWorkspaceSender V19MotionProof
open V19FlowProofPlan V19ResponderProofLink V19RecordProofLink V19RecordProofRetain
open V19PublicKey V19RecordProofErase V19RecordProofDriver
open V19HeavyParentInstrument V19ResponderProofDriver
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19HeavyOperationalRecorder.anchor from V19HeavyOperationalRecorder
open private OwfCommit.V19HeavyPublicRecorder.trialPred
  OwfCommit.V19HeavyPublicRecorder.stopPred from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "T" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n a + 1)
local notation "W" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Bank" => V19HeavyBankSize.capacity I f n T
local notation "X" => ((G.setup b).sender)
local notation "Copy" => Fin ((S).copies.count n)

local instance : Fintype (X).Outcome := (X).finiteOutcome
local instance : Fintype (X).Estimate := (X).finiteEstimate

abbrev installed := ((G.setup b).input b).native.recorder

abbrev outer := OwfCommit.V19HeavyOperationalRecorder.anchor I f (X).circuit n h
  (X).reflects sign (X).factory (X).blank a

local notation "Q" => installed G b
local notation "J" => outer G b
local notation "L" => G.trial none

variable {D k : ℕ} (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory)

abbrev inner := (onData L W G.rootRef).comp pad

def used (j : ℕ) := j * ((Q).T - 1)

def rel (j : ℕ) : V19ResponderProofLink.Relation (Q).circuit.memory D :=
  relation J Bank G.sourceRef (used G b j) (inner G pad)

theorem step (j : ℕ) : used G b j + (Q).T - 1 = used G b (j+1) := by
  unfold used
  rw [Nat.succ_mul]
  have pos : 0 < (Q).T := Nat.zero_lt_succ _
  omega

theorem room (j : ℕ) (hj : j < (V19PublicTheorem.protocol I.wire f).rounds n) :
    used G b j + (Q).T - 1 ≤ Bank := by
  rw [step]
  exact (Nat.mul_le_mul (Nat.succ_le_of_lt hj) (Nat.sub_le _ 1)).trans (Nat.le_succ _)

theorem zero (j : ℕ) : rel G b pad j 0 0 := by
  unfold rel relation
  rw [map_zero]
  exact restrict_zero

theorem weaken (j : ℕ) (U V) (e : rel G b pad (j+1) U V) :
    rel G b pad j U V :=
  Restricts.mono e (Nat.mul_le_mul_right _ (Nat.le_succ j))

variable (P : Stages (installed G b) D k)
local notation "H" => (V19PublicTheorem.protocol I.wire f).rounds n

def ready (c : Fin ((S).componentsPred n+1))
    (pre : ∀ j, j < H → ∀ t ctrl i,
      sourceSite (I := I) (f := f) (normal := h) c j = some i →
      Match (rel G b pad j) (rel G b pad (j+1)) (fun y => y.2.2.2.isSome)
        (P.pre j t ctrl i) P.captureTime (V19RecordProofPlan.source Q i t ctrl))
    (ordinary : ∀ j, j < H → ∀ t ctrl, Live
      (fun A B => A = pad B) (fun A B => A = pad B) id
      (P.send j t ctrl) P.sendTime (Program.send (G.circuit.send j t ctrl)))
    (root : ∀ j, j < H → ∀ t m ctrl i, rootSite (I := I) (f := f) c j = some i →
      ∀ B, inner G pad (eval (P.after j t m ctrl i) P.postTime [] B) =
        ipull (((X).factory i t m ctrl).liveStopped W)
          (fun z => inner G pad (B (V19RecorderInstrument.priorSlots (F := F) (n := n) some z)))) :
    Ready (driver Q c P) (data Q c) (projected Q c) H :=
  V19RecordProofDriver.ready Q c P (fun _ _ _ _ _ => rfl) (rel G b pad) (zero G b pad)
    (fun j A B _ => weaken G b pad j A B) pre
    (fun j hj t ctrl =>
      outer_send J Bank G.sourceRef (used G b (j+1)) (inner G pad)
        ((X).circuit.send j t ctrl) (P.send j t ctrl) (map_zero _)
        (inner_send L W G.rootRef pad (G.circuit.send j t ctrl) (P.send j t ctrl)
          (map_zero _) (ordinary j hj t ctrl)))
    (fun j hj t m ctrl i hi =>
      V19RecordProofRetain.root J Bank G.sourceRef (used G b (j+1)) (inner G pad)
        ((X).factory i t m ctrl) W
        (fun z => V19RecorderInstrument.priorSlots (F := F) (n := n) some z)
        (P.after j t m ctrl i) (root j hj t m ctrl i hi))

end
end OwfCommit.V19RecordProofSetup
