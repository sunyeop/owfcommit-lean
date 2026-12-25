import V19SlotProofFinalVerified

/-! Keep the repair test tied to the original trial even when the
coarse label is filtered by the selected public transcript. Both
operations use the same forward and reverse gate programs. -/
namespace OwfCommit.V19SlotProofFinalMixed

open ClassicalInteraction V19GaugeProof V19MotionProof
open V19FinishProof (score FirstExact LastExact)
open V19SlotProofFinalScheme (beginRun finalRun healRun)
open V19SlotProofFinalFirst (first_exact_read)
open V19SlotProofFinalRead (full slice)
open V19SlotProofFinalPhysical (whole sample restricted_score)
open V19SlotProofReport (state)
open V19TrialDilation (forward)
open V19UniformEstimateRepair (repair damage)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

variable {X Y α : Type} [Fintype X] [Fintype Y] {d p k indices fingerprints : ℕ}
    (J : Instrument X d) (I : Instrument Y (localDim J))
    (read raw : Fin (localDim J) → Record indices fingerprints) (accept : Y → Bool)
    (e : Fin d ↪ Fin (2^p)) (a : Fin (localDim J) ↪ Fin (2^p))
    (b : Fin (localDim I) ↪ Fin (2^p)) (C : Components (Record indices fingerprints) (2^p) k)
    (old : Run (Record indices fingerprints) (2^p) k 1)
    (target : Fin indices → Bool) (out : Fin (localDim J) → Option α)
    (fuel : ℕ) (time : p ≤ k)
    (f : Bits p → Option α) (correct : ∀ i, f (state (a i)) = out i)
    (h : Valid J I raw accept e a b { C with read := old })
    (coarse : Reads a read C.read)

include h

theorem heal (z : Record indices fingerprints) :
    Exact a (healRun C fuel z).plan (repairTicks 3 1 1 fuel)
      (repair I (damage (forward J) raw z) accept fuel) := by
  let A := { C with read := old }
  exact healLive_exact I a b (goodTest A) (observedCheck A z) A.estimate A.eraseEstimate
    _ accept fuel h.blankI (good_exact I b accept A.estimate A.test h.estimate h.test)
    (observedCheck_exact J I raw accept e a b A h z) h.estimate h.eraseEstimate

include coarse in
theorem normal :
    LocalExact J read (fun z => repair I (damage (forward J) raw z) accept fuel)
      e (source C fuel).plan (duration fuel) := by
  apply cycle_exact J read e a (trialRead C) C.eraseTrial h.blankJ
    (grouped_exact J a read C.trial C.read h.trial coarse) h.eraseTrial (healRun C fuel)
  exact heal J I raw accept e a b C old fuel h

include correct coarse in
theorem first :
    FirstExact J read (fun z => repair I (damage (forward J) raw z) accept fuel)
      target out (slice e) (beginRun (whole p) (sample f) C target fuel time).plan
      (V19SlotProofFinalFirst.duration (repairTicks 3 1 1 fuel)) :=
  first_exact_read J read _ target out e a C.trial C.read (healRun C fuel)
    C.eraseTrial h.trial (heal J I raw accept e a b C old fuel h) h.eraseTrial _
    (restricted_score a f out time correct) h.blankJ coarse

include correct in
theorem last :
    LastExact J out (slice e) (finalRun (whole p) (sample f) C time).plan 2 :=
  V19SlotProofFinalPhysical.last J I raw accept e a b { C with read := old }
    out time f correct h

end
end OwfCommit.V19SlotProofFinalMixed
