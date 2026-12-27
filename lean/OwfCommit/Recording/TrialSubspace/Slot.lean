import OwfCommit.Recording.TrialSubspace.Cycle
import OwfCommit.Recording.TrialSubspace.Repair
import OwfCommit.Recording.TrialSubspace.Mask

/-! One active slot. Both classical interfaces use the same coarse
measurement and the same sequence of repair tests and resets. -/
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

variable {d D k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- The forward words, binary and coarse measurements, and the two
erasures used on a single trial with its estimator. -/
structure Components (Z : Type) (D k : ℕ) where
  trial : Run Unit D k 1
  read : Run Z D k 1
  estimate : Run Unit D k 1
  test : Run Bool D k 1
  before : Run Unit D k 1
  observedTest : Z → Run Bool D k 1
  after : Run Unit D k 1
  eraseEstimate : Run Unit D k 1
  eraseTrial : Run Unit D k 1

variable (J : Instrument X d) (I : Instrument Y (localDim J))
  (read : Fin (localDim J) → Z) (accept : Y → Bool)
  (e : Fin d ↪ Fin D) (a : Fin (localDim J) ↪ Fin D) (b : Fin (localDim I) ↪ Fin D)
  (C : Components Z D k)

structure Valid : Prop where
  blankJ : ∀ i, a (blank J i) = e i
  blankI : ∀ i, b (blank I i) = a i
  trial : Exact a C.trial.plan 1 (applyGate (forward J))
  coarse : Reads a read C.read
  estimate : Exact b C.estimate.plan 1 (applyGate (forward I))
  test : Reads b (accepted I accept) C.test
  observedTest : ∀ z, Reads b (matchesBlank I read z) (C.observedTest z)
  move : ∃ V : unitaryGroup (Fin (localDim I)) ℂ,
    (V : Operator (localDim I)) * init I = init I * (forward J : Operator (localDim J)) ∧
    Exact b C.before.plan 1 (applyGate V) ∧ Exact b C.after.plan 1 (applyGate (star V))
  eraseEstimate : Resets a b C.eraseEstimate
  eraseTrial : Resets e a C.eraseTrial

def trialRead : Run Z D k 3 := rotate C.trial C.read C.trial

def goodTest : Run Bool D k 3 := rotate C.estimate C.test C.estimate

def observedCheck (z : Z) : Run Bool D k 3 := rotate C.before (C.observedTest z) C.after

def duration (fuel : ℕ) := 3 + (repairTicks 3 1 1 fuel + 1)

theorem duration_eq (fuel : ℕ) : duration fuel = 9 + 6*fuel := by
  rw [duration, repairTicks, cleanupTicks_eq]
  ring

def source (fuel : ℕ) : Run Bool D k (duration fuel) :=
  cycle (trialRead C)
    (fun z => healLive (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel)
    C.eraseTrial (fun _ x => x)

def recorded (fuel : ℕ) : Run Z D k (duration fuel) :=
  cycle (trialRead C)
    (fun z => heal (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel)
    C.eraseTrial (fun z _ => z)

variable (H : Valid J I read accept e a b C)
include H

theorem observedCheck_exact (z : Z) :
    Exact b (observedCheck C z).plan 3 (observed I (damage (forward J) read z)).instrument := by
  obtain ⟨V,h,hf,hb⟩ := H.move
  exact observed_exact I b _ V read z C.before (C.observedTest z) C.after hf (H.observedTest z) hb h

theorem source_exact (fuel : ℕ) :
    LocalExact J read (fun z => repair I (damage (forward J) read z) accept fuel)
      e (source C fuel).plan (duration fuel) := by
  apply cycle_exact J read e a (trialRead C) C.eraseTrial H.blankJ
    (grouped_exact J a read C.trial C.read H.trial H.coarse) H.eraseTrial
    (fun z => healLive (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel)
  intro z
  exact healLive_exact I a b (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate
    _ accept fuel H.blankI (good_exact I b accept C.estimate C.test H.estimate H.test)
    (observedCheck_exact J I read accept e a b C H z) H.estimate H.eraseEstimate

theorem recorded_exact (fuel : ℕ) :
    RecordExact J read (fun z => unitRepair I (damage (forward J) read z) accept fuel)
      e (recorded C fuel).plan (duration fuel) := by
  apply record_exact J read e a (trialRead C) C.eraseTrial H.blankJ
    (grouped_exact J a read C.trial C.read H.trial H.coarse) H.eraseTrial
    (fun z => heal (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel)
  intro z
  exact heal_exact I a b (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate
    _ accept fuel H.blankI (good_exact I b accept C.estimate C.test H.estimate H.test)
    (observedCheck_exact J I read accept e a b C H z) H.estimate H.eraseEstimate

end
end OwfCommit.TrialSubspace
