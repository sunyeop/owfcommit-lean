import OwfCommit.Recording.ResponseSampler.Sequence

/-! Inject the key only after the mask, recover the selected arrival, and continue the native suffix. -/
namespace OwfCommit.ResponseSamplerPost

open ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open ResponseSamplerLink
open ResponseSamplerEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening PrivateStopping
open HeavyParentInstrument EffectBound UniformCollision
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerDriver
open BranchExecution FirstHitContinuation
open private OwfCommit.UniformCollision.replyTo OwfCommit.UniformCollision.routeStep
  OwfCommit.UniformCollision.arrivalRoute OwfCommit.UniformCollision.maskCode
  OwfCommit.UniformCollision.stepCode OwfCommit.UniformCollision.nativeStep from OwfCommit.Binding.Reduction.UniformCollision

open ResponseSamplerRoute ResponseSamplerRound ResponseSamplerSequence
open PreKeyExecution (boundary)

variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
    (choose : Select A n M) (active : Active A n) (i : Fin (A.copies.count n))
    (key : Bits (A.setup n).keyWidth) (z : Rest A n i)

abbrev total := (R.protocol A.copies.protocol).rounds n
abbrev offset := answerAt A n i + 1
abbrev later := total A n R - offset A n i
abbrev postTime := P.block + later A n R i * P.sendTime

def post (m : Saved C M) : Plan (Option (Record C M)) d k :=
  let tape := inject A n i key z
  let ready := reply A n R tape m.1 m.2
  bind (arrive P A n R choose active tape i ready) P.block
    (fun p => tail P A n R tape p (offset A n i) (later A n R i))

variable (D : Recording C) (project : D.Memory → M)
    (h : Ready P D project (total A n R))

theorem post_live (fit : offset A n i ≤ total A n R) (m : SavedLabel D) :
    Live (h.rel (answerAt A n i)) (h.rel (total A n R)) (row D project)
      (post P A n R choose active i key z (saved D project m)) (postTime P A n R i)
      (postKey D A n R (select A n choose D project) active i key z (some m)) := by
  let u := inject A n i key z
  let x := OwfCommit.UniformCollision.replyTo D A n R u m.transcript m.packet
  have fst := arrive_live P A n R choose active u D project h i fit x
  have ht : offset A n i + later A n R i = total A n R := Nat.add_sub_of_le fit
  intro B E hb he linked
  unfold post postTime postKey resume
  rw [pull_continueWith,pull_continueWith,pull_constant,eval_bind]
  dsimp only [saved]
  rw [reply_eq]
  apply fst
  · exact (suffix_zero A n R u D _ _ B).trans hb
  · exact (tail_zero P A n R u _ _ E).trans he
  intro p
  refine tail_live P A n R u D project h (some p) (offset A n i) (later A n R i)
    ht.le B E hb he ?_
  rw [ht]
  exact linked

theorem post_zero (B : Option (RowLabel D) → Operator C.memory) :
    pull (postKey D A n R (select A n choose D project) active i key z none) B = B none := by
  unfold postKey resume
  rw [pull_continueWith,pull_continueWith,pull_constant]
  exact (pull_constant none _).trans (suffix_zero A n R (inject A n i key z) D _ _ B)

end
end OwfCommit.ResponseSamplerPost
