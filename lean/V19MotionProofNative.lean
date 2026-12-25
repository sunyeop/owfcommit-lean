import V19MotionProofBuild
import V19HeavyOperationalRecorder

/-! Apply the source plan at any one public recorder cut. The common
anchor gives the same blank coordinates for every transcript. -/
namespace OwfCommit.V19MotionProof

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments V19PublicKey
open V19FlowProofPlan (eval)
open V19HeavyCyclicOperations (single)
open V19HeavyOperationalRecorder (SourceRepair recorder)
open V19RetainedWorkspace (dim)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyPublicRecorder.trialPred OwfCommit.V19HeavyPublicRecorder.stopPred
  OwfCommit.V19HeavyPublicRecorder.padPred from V19HeavyPublicRecorder

/-- Restrict the encoded sender observable and leave the inner bank intact. -/
def inner {X : Type} [Fintype X] {m D : ℕ} (J : Instrument X m) (w r : ℕ)
    (e : Fin m ↪ Fin D) : Operator D →ₗ[ℂ] Operator (dim J w r) :=
  (V19HeavyHistoryWorkspace.onData J w r).comp
    ({toFun := fun M => M.submatrix e e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl} : Operator D →ₗ[ℂ] Operator m)

theorem inner_apply {X : Type} [Fintype X] {m D : ℕ} (J : Instrument X m) (w r : ℕ)
    (e : Fin m ↪ Fin D) (M : Operator D) :
    inner J w r e M =
      (V19HeavyWorkspaceSender.retainedLayout J w r).extend
        (V19HeavyWorkspaceSender.retainedLayout J w r) (M.submatrix e e) := rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev grid := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((grid I f).copies.count n)
variable (normal : (grid I f).normal n = true) (L : V19InstrumentReflection.Implementation C)
  (sign : Bool) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control →
    RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
  (init : Fin C.memory) (accuracy b estimates ref : ℕ) (reference : Fin ref)
  (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : SourceRepair I f C n normal L sign factory init accuracy b estimates)

local notation "W₀" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n accuracy + 1)
local notation "T₀" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "M₀" => (OwfCommit.V19HeavyPublicRecorder.padPred I f n + 1)
local notation "B₀" => (V19HeavyBankSize.capacity I f n T₀)
local notation "G₀" => (2^V19SourceExtraction.fingerprintBits (d n) b)
local notation "pos" => (OwfCommit.V19PublicModel.positive I f normal)
local notation "fam" => (V19HeavySharedRecorder.family I f C n normal factory pos L sign init W₀)
local notation "anchor" => (V19HeavyCommonWorkspace.atPrefix fam none)
local notation "Q" => (recorder I f C n normal L sign factory init accuracy b estimates ref reference estimate repair)

variable (i : Copy I f n) (t : Transcript) (u : C.Control)
local notation "trial" => (V19HeavySharedRecorder.instrument I f C n normal factory pos L sign init W₀ i t u)
local notation "slot" => (single I f C n b trial (repair i t u))
local notation "N" => (dim anchor B₀ ref)

private theorem padded_eq (n : ℕ) :
    2 ^ Nat.clog 2 (V19PendingSelection.padded n - 1 + 1) =
      V19PendingSelection.padded n - 1 + 1 := by
  have h : 1 ≤ V19PendingSelection.padded n := Nat.succ_le_of_lt
    (by unfold V19PendingSelection.padded; positivity)
  rw [Nat.sub_add_cancel h]
  unfold V19PendingSelection.padded
  rw [Nat.clog_pow _ _ Nat.one_lt_two]

theorem stop_power : 2 ^ Nat.clog 2 T₀ = T₀ := by
  unfold OwfCommit.V19HeavyPublicRecorder.stopPred V19PublicModelSchedule.stops
  exact padded_eq _

theorem slot_power : 2 ^ Nat.clog 2 M₀ = M₀ := by
  unfold OwfCommit.V19HeavyPublicRecorder.padPred V19PublicModelSchedule.paddedSlots
  exact padded_eq _

def scheduled {p k : ℕ}
    (source : V19FlowProofPlan.Plan (Option (Fin estimates)) (2^p) k) (sourceTime : ℕ)
    (read : Fin estimates → Fin M₀ → Fin G₀ → V19FlowProofPlan.Plan Bool (2^p) k)
    (readTime : ℕ) : Build T₀ M₀ estimates G₀ p k where
  positionBits := Nat.clog 2 T₀
  positionEq := stop_power I f n accuracy
  slotBits := Nat.clog 2 M₀
  slotEq := slot_power I f n
  seedBits := V19SourceExtraction.fingerprintBits (d n) b
  seedEq := rfl
  estimate := source
  estimateTime := sourceTime
  operation := read
  operationTime := readTime

theorem active {p k : ℕ} (A : Build T₀ M₀ estimates G₀ p k)
    (encode : Operator (2^p) →ₗ[ℂ] Operator C.memory) (ok : A.Fits)
    (estimate_ok : ∀ H, encode (eval A.estimate A.estimateTime [] H) =
      ipull (estimate i t u) (fun y => encode (H y)))
    (operation_ok : ∀ a c g H, encode (eval (A.operation a c g) A.operationTime [] H) =
      localPull trial ((slot).read c g) (repair i t u a c g) (fun z => encode (H z)))
    {used : ℕ} (fits : used+T₀-1 ≤ B₀)
    (H : V19SourceInstrument.Label T₀ M₀ estimates G₀ (V19ProtectedMiss.indicesAt n) (2^b) → Operator N)
    (Z : Bool → Operator (2^p))
    (h : ∀ y, Restricts anchor B₀ ref (used+T₀-1) (H y) (encode (Z y.2.2.2.isSome))) :
    Restricts anchor B₀ ref used (ipull (V19SourceInstrument.instrument (T := T₀)
      (V19RawSource.withoutHeavy ((Q).ops i t u)) true) H)
      (encode (eval A.script.plan A.script.time [] Z)) :=
  A.correct (J := trial) (W := B₀) (r := ref) (S := slot) (I := estimate i t u) (encode := encode)
    ok estimate_ok operation_ok fits H Z h

end
end OwfCommit.V19MotionProof
