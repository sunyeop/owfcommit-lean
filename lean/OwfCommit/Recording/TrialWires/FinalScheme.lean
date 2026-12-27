import OwfCommit.Recording.TrialWires.FinalFirst
import OwfCommit.Extraction.CandidateCheck.Plan

/-! The two local measurements of a source slot, and the bounded
program assembled from these fields and the ordinary source steps. -/
namespace OwfCommit.TrialWireFinalScheme

open ClassicalInteraction TrialSubspace CandidateCheck RepairOperation
open SourceStopExecution.Recorder (Record)
open UniformEstimateRepair (repair damage)
open TrialWireFinalRead (full last last_exact slice)
open TrialWireFinalFirst (first first_exact)
open TrialDilation (forward)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false

variable {d q k indices fingerprints padded estimates seeds D t s : ℕ} {α X Y : Type}
    [Fintype X] [Fintype Y]

local notation "Z" => Record indices fingerprints

def healRun (C : Components Z D k) (fuel : ℕ) (z : Z) :=
  healLive (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel

def beginRun (a : Fin d ↪ Fin (2^q)) (out : Fin d → Option α)
    (C : Components Z (2^q) k) (target : Fin indices → Bool) (fuel : ℕ) (time : q ≤ k) :=
  first C.trial C.read (full a out time) (healRun C fuel) C.eraseTrial target

def finalRun (a : Fin d ↪ Fin (2^q)) (out : Fin d → Option α)
    (C : Components Z (2^q) k) (time : q ≤ k) :=
  last a out C.trial time

variable (J : Instrument X d) (I : Instrument Y (localDim J))
    (read : Fin (localDim J) → Record indices fingerprints) (accept : Y → Bool)
    (e : Fin d ↪ Fin (2^q)) (a : Fin (localDim J) ↪ Fin (2^q))
    (b : Fin (localDim I) ↪ Fin (2^q)) (C : Components (Record indices fingerprints) (2^q) k)
    (target : Fin indices → Bool) (out : Fin (localDim J) → Option α)
    (fuel : ℕ) (time : q ≤ k)

theorem begin_exact (h : Valid J I read accept e a b C) :
    FirstExact J read (fun z => repair I (damage (forward J) read z) accept fuel)
      target out (slice e) (beginRun a out C target fuel time).plan
      (TrialWireFinalFirst.duration (repairTicks 3 1 1 fuel)) := by
  refine first_exact J read _ target out e a C.trial C.read (healRun C fuel)
    C.eraseTrial time h.trial ?_ h.eraseTrial h.blankJ h.coarse
  intro z
  exact healLive_exact I a b (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate
    _ accept fuel h.blankI (good_exact I b accept C.estimate C.test h.estimate h.test)
    (observedCheck_exact J I read accept e a b C h z) h.estimate h.eraseEstimate

theorem final_exact (h : Valid J I read accept e a b C) :
    LastExact J out (slice e) (finalRun a out C time).plan 2 :=
  last_exact J e a out C.trial time h.blankJ h.trial

theorem clock (fuel : ℕ) : TrialWireFinalFirst.duration (repairTicks 3 1 1 fuel) =
    TrialSubspace.duration fuel := by
  unfold TrialWireFinalFirst.duration TrialSubspace.duration
  omega

variable (P : Steps padded estimates seeds D k)
    (A : Fin estimates → Fin padded → Fin seeds → Run (Bool × Option α) D k t)
    (B : Run (Option α) D k s)

def scheme : Scheme α padded estimates seeds D k where
  steps := P
  first i c g := (A i c g).plan
  firstTime := t
  last := B.plan
  lastTime := s

theorem bounds (fit : P.Bounds) : (scheme P A B).Bounds :=
  ⟨fit,fun i c g => (A i c g).bound,B.bound⟩

end
end OwfCommit.TrialWireFinalScheme
