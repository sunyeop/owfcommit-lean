import OwfCommit.Recording.RepairOperations.Build
import OwfCommit.Recording.HeavySources.OperationalRecorder

/-! Apply the source plan at any one public recorder cut. The common
anchor gives the same blank coordinates for every transcript. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments PublicHashKey
open MeasuredProgramPlan (eval)
open HeavyCyclicOperations (single)
open HeavyOperationalRecorder (SourceRepair recorder)
open RetainedWorkspace (dim)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred OwfCommit.HeavyPublicRecorder.stopPred
  OwfCommit.HeavyPublicRecorder.padPred from OwfCommit.Recording.HeavySources.PublicRecorder

/-- Restrict the encoded sender observable and leave the inner bank intact. -/
def inner {X : Type} [Fintype X] {m D : ℕ} (J : Instrument X m) (w r : ℕ)
    (e : Fin m ↪ Fin D) : Operator D →ₗ[ℂ] Operator (dim J w r) :=
  (HeavyHistoryWorkspace.onData J w r).comp
    ({toFun := fun M => M.submatrix e e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl} : Operator D →ₗ[ℂ] Operator m)

theorem inner_apply {X : Type} [Fintype X] {m D : ℕ} (J : Instrument X m) (w r : ℕ)
    (e : Fin m ↪ Fin D) (M : Operator D) :
    inner J w r e M =
      (HeavyWorkspaceSender.retainedLayout J w r).extend
        (HeavyWorkspaceSender.retainedLayout J w r) (M.submatrix e e) := rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev grid := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((grid I f).copies.count n)
variable (normal : (grid I f).normal n = true) (L : InstrumentReflection.Implementation C)
  (sign : Bool) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control →
    RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
  (init : Fin C.memory) (accuracy b estimates ref : ℕ) (reference : Fin ref)
  (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : SourceRepair I f C n normal L sign factory init accuracy b estimates)

local notation "W₀" => (OwfCommit.HeavyPublicRecorder.trialPred I f n accuracy + 1)
local notation "T₀" => (OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "M₀" => (OwfCommit.HeavyPublicRecorder.padPred I f n + 1)
local notation "B₀" => (HeavyBankSize.capacity I f n T₀)
local notation "G₀" => (2^TreeSourceExtraction.fingerprintBits (d n) b)
local notation "pos" => (OwfCommit.PublicModel.positive I f normal)
local notation "fam" => (HeavySharedRecorder.family I f C n normal factory pos L sign init W₀)
local notation "anchor" => (HeavyCommonWorkspace.atPrefix fam none)
local notation "Q" => (recorder I f C n normal L sign factory init accuracy b estimates ref reference estimate repair)

variable (i : Copy I f n) (t : Transcript) (u : C.Control)
local notation "trial" => (HeavySharedRecorder.instrument I f C n normal factory pos L sign init W₀ i t u)
local notation "slot" => (single I f C n b trial (repair i t u))
local notation "N" => (dim anchor B₀ ref)

private theorem padded_eq (n : ℕ) :
    2 ^ Nat.clog 2 (PendingSelection.padded n - 1 + 1) =
      PendingSelection.padded n - 1 + 1 := by
  have h : 1 ≤ PendingSelection.padded n := Nat.succ_le_of_lt
    (by unfold PendingSelection.padded; positivity)
  rw [Nat.sub_add_cancel h]
  unfold PendingSelection.padded
  rw [Nat.clog_pow _ _ Nat.one_lt_two]

theorem stop_power : 2 ^ Nat.clog 2 T₀ = T₀ := by
  unfold OwfCommit.HeavyPublicRecorder.stopPred PublicModelSchedule.stops
  exact padded_eq _

theorem slot_power : 2 ^ Nat.clog 2 M₀ = M₀ := by
  unfold OwfCommit.HeavyPublicRecorder.padPred PublicModelSchedule.paddedSlots
  exact padded_eq _

def scheduled {p k : ℕ}
    (source : MeasuredProgramPlan.Plan (Option (Fin estimates)) (2^p) k) (sourceTime : ℕ)
    (read : Fin estimates → Fin M₀ → Fin G₀ → MeasuredProgramPlan.Plan Bool (2^p) k)
    (readTime : ℕ) : Build T₀ M₀ estimates G₀ p k where
  positionBits := Nat.clog 2 T₀
  positionEq := stop_power I f n accuracy
  slotBits := Nat.clog 2 M₀
  slotEq := slot_power I f n
  seedBits := TreeSourceExtraction.fingerprintBits (d n) b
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
    (H : SourceInstrument.Label T₀ M₀ estimates G₀ (ProtectedMiss.indicesAt n) (2^b) → Operator N)
    (Z : Bool → Operator (2^p))
    (h : ∀ y, Restricts anchor B₀ ref (used+T₀-1) (H y) (encode (Z y.2.2.2.isSome))) :
    Restricts anchor B₀ ref used (ipull (SourceInstrument.instrument (T := T₀)
      (RawSource.withoutHeavy ((Q).ops i t u)) true) H)
      (encode (eval A.script.plan A.script.time [] Z)) :=
  A.correct (J := trial) (W := B₀) (r := ref) (S := slot) (I := estimate i t u) (encode := encode)
    ok estimate_ok operation_ok fits H Z h

end
end OwfCommit.RepairOperation
