import OwfCommit.Recording.TrialSubspace.Slot
import OwfCommit.Recording.TrialSubspace.Estimate
import OwfCommit.Recording.Roots.RootRepairGate

/-! Specialization of the active-slot schedules to the native source
estimator, its local repair and the root cycle. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Source

open PublicHashKey NativeSenderOpening ProverInstruments SourceStopExecution.Recorder
open private OwfCommit.UniformEstimateRepair.localOperations from OwfCommit.Recording.Estimates.UniformEstimateRepair

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
  (sign : Bool) (pairs : ℕ)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (ctrl : C.Control)
  {D k u s v : ℕ}

abbrev sourceDilation :=
  Native.sourceGuessDilation I f C n normal (HeavyInstalledEstimate.component I f n i) i sign t ctrl

local notation "G₀" => (sourceDilation I f C n normal sign i t ctrl)

theorem estimateAt_exact
    (e : Fin C.memory ↪ Fin D) (a : Fin (C.memory * (3*(G₀).workspace)) ↪ Fin D)
    (prep : Run Unit D k u) (P Q : Run Bool D k v) (reset : Run Unit D k s)
    (hp : Prepares e a (Layout.J G₀) prep)
    (hP : Exact a P.plan v (testA G₀).instrument)
    (hQ : Exact a Q.plan v (testB G₀).instrument)
    (hr : Erases e a (StateRecoveryChannel.channel (Layout.J G₀) (Layout.J_iso G₀)) reset) :
    Exact e (estimate prep P Q reset pairs).plan (u + (scoredTicks v pairs + s))
      (HeavyInstalledEstimate.estimateAt I f C n normal sign pairs i t ctrl) :=
  estimate_exact G₀ e a prep P Q reset pairs hp hP hQ hr

variable (bits padded : ℕ) (J : Instrument (HeavyFreshTrial.Opened I f n) C.memory)

abbrev controller :=
  OwfCommit.UniformEstimateRepair.localOperations
    I f C n normal sign pairs bits padded J i t ctrl

local notation "R₀" => (controller I f C n normal sign pairs i t ctrl bits padded J)

def sourceAccept (pairs fuel : ℕ) (y : Fin (2*(pairs+1)+1))
    (x : Option (Fin (2*(pairs+1)+1))) : Bool :=
  decide (|HeavyInstalledEstimate.rawValue pairs x -
    HeavyInstalledEstimate.rawValue pairs (some y)| ≤ PublicRepairSchedule.η fuel/2)

theorem nativeLocal_exact (fuel : ℕ) (y : Fin (2*(pairs+1)+1))
    (slot : Fin padded) (seed : Fin (2^TreeSourceExtraction.fingerprintBits (d n) bits))
    (e : Fin C.memory ↪ Fin D) (a : Fin (localDim J) ↪ Fin D)
    (b : Fin (localDim (R₀).estimate) ↪ Fin D)
    (P : Components (Record (ProtectedMiss.indicesAt n) (2^bits)) D k)
    (H : Valid J (R₀).estimate ((R₀).read slot seed) (sourceAccept pairs fuel y) e a b P) :
    LocalExact J ((R₀).read slot seed)
      (nativeLocal I f C n normal sign pairs bits padded J fuel i t ctrl y slot seed)
      e (source P fuel).plan (duration fuel) :=
  source_exact J (R₀).estimate _ _ e a b P H fuel

end Source

section Root

open RootRepairGate (activeEstimate workingRepair localRead)
variable {d D k : ℕ} {A Y : Type} [Fintype A] [Fintype Y]
    (J : Instrument (Option A) d) (est : Unit → Instrument Y d)
    (value : Y → ℝ) (tolerance : ℝ) (fuel : ℕ) (y : Y)

theorem workingRepair_exact (e : Fin d ↪ Fin D) (a : Fin (localDim J) ↪ Fin D)
    (b : Fin (localDim (activeEstimate J est ())) ↪ Fin D)
    (P : Components (Option A) D k)
    (H : Valid J (activeEstimate J est ()) (localRead J id)
      (fun x => decide (|value x - value y| ≤ tolerance)) e a b P) :
    RecordExact J (localRead J id)
      (fun z => workingRepair J est value tolerance fuel () y
        (damage (forward J) (localRead J id) z))
      e (recorded P fuel).plan (duration fuel) :=
  recorded_exact J (activeEstimate J est ()) _ _ e a b P H fuel

end Root

end
end OwfCommit.TrialSubspace
