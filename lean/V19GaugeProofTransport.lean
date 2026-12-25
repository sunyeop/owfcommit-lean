import V19GaugeProofEquivalent
import V19GaugeProofSlot

/-! A source or root cycle may use a different Kraus implementation of
the estimate, including after extending it over the trial workspace. -/
namespace OwfCommit.V19GaugeProof

open ClassicalInteraction Matrix V19FlowProofPlan V19MotionProof
open V19ResponderProofLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open V19HeavySourceEstimate V19UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open V19TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d D k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

theorem Same.exact {I J : Instrument Y d} (h : Same I J)
    {e : Fin d ↪ Fin D} {P : Plan Y D k} {t : ℕ} (p : Exact e P t I) :
    Exact e P t J := by
  intro E
  rw [p, h _]

variable (J : Instrument X d) (I I' : Instrument Y (localDim J))
  (read : Fin (localDim J) → Z) (accept : Y → Bool)
  (e : Fin d ↪ Fin D) (a : Fin (localDim J) ↪ Fin D) (b : Fin (localDim I) ↪ Fin D)
  (C : Components Z D k) (H : Valid J I read accept e a b C) (h : Same I I')
include H h

theorem source_congr (fuel : ℕ) :
    LocalExact J read (fun z => repair I' (damage (forward J) read z) accept fuel)
      e (source C fuel).plan (duration fuel) := by
  apply cycle_exact J read e a (trialRead C) C.eraseTrial H.blankJ
    (grouped_exact J a read C.trial C.read H.trial H.coarse) H.eraseTrial
    (fun z => healLive (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel)
  intro z
  apply (h.repair _ _ _).exact
  exact healLive_exact I a b (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate
    _ accept fuel H.blankI (good_exact I b accept C.estimate C.test H.estimate H.test)
    (observedCheck_exact J I read accept e a b C H z) H.estimate H.eraseEstimate

theorem recorded_congr (fuel : ℕ) :
    RecordExact J read (fun z => unitRepair I' (damage (forward J) read z) accept fuel)
      e (recorded C fuel).plan (duration fuel) := by
  apply record_exact J read e a (trialRead C) C.eraseTrial H.blankJ
    (grouped_exact J a read C.trial C.read H.trial H.coarse) H.eraseTrial
    (fun z => heal (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate fuel)
  intro z
  apply (h.unit_repair _ _ _).exact
  exact heal_exact I a b (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate
    _ accept fuel H.blankI (good_exact I b accept C.estimate C.test H.estimate H.test)
    (observedCheck_exact J I read accept e a b C H z) H.estimate H.eraseEstimate

end
end OwfCommit.V19GaugeProof
