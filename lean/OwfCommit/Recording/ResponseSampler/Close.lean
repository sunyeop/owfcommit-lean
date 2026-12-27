import OwfCommit.Recording.ResponseSampler.Post
import OwfCommit.Recording.ResponseSampler.Copy

/-! The projected measurements supply the very same challenge and final output on a fixed tape. -/
namespace OwfCommit.ResponseSamplerClose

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
open NativeTargetHash PublicHashKey
open ResponseSamplerRoute ResponseSamplerRound ResponseSamplerSequence ResponseSamplerPost
open ResponseSamplerTrial (pairWidth)
open ResponseSamplerBranch (Choose)
open ResponseSamplerCopy (resumeWith fixed)
open UniformCollisionBackend (Terminal)
open FairTapeMachine (append)
open PreKeyExecution (boundary)
open PermutationDecoder (binary)
open private OwfCommit.OrderedArrival.answer_fits from OwfCommit.Binding.Ordered.OrderedArrival

variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    {b : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily b) (n w : ℕ)
    (R : PublicStop.Rule)
private abbrev S := ProtocolGrid.schedule I.wire f

abbrev Output (C : Circuit) (d k : ℕ) :=
  Tape (S I f) n → Bits (F.width n) → Option (Bits (F.width n)) → Transcript → C.Control →
    Plan (Option (Bits (F.width n))) d k

variable (i : Fin ((S I f).copies.count n)) (z : Rest (S I f) n i)
    (choose : Select (S I f) n M) (active : Active (S I f) n)
    (slots : M → Fin ((S I f).copies.count n) → RecordedRun.Slots F n (2^w))
    (dummy : Bits (F.width n)) (out : Output I f n C d k) (last : ℕ)
    (feed : Choose F n) (l : Fin (2^w))

def continued (m : Saved C M) : Plan (Option (Bits (pairWidth F n))) d k :=
  let a := slots m.2.2.2 i l
  let x := a.getD dummy
  let key := KeyInjection.send I f n (feed x)
  let tape := inject (S I f) n i key z
  ResponseSamplerLocal.map
    (bind (post P (S I f) n R choose active i key z m) (postTime P (S I f) n R i)
      (fun r => r.elim (constant none) (fun y => out tape x a y.1 y.2.1)))
    (Option.map (append x))

def full (m : M) : Plan (Option (Bits (pairWidth F n))) d k :=
  bind (beginAt P (S I f) n R choose active i z m) ((boundary (S I f) n i+1)*P.block)
    (fun o => o.elim (constant none)
      (continued P I f n w R i z choose active slots dummy out feed l))

abbrev ticks := (boundary (S I f) n i+1)*P.block + (postTime P (S I f) n R i+last)

variable (D : Recording C) (project : D.Memory → M) (read : Terminal I f C n)
    (h : Ready P D project (total (S I f) n R))
    (terminal : ∀ tape x a t c, Final (h.rel (total (S I f) n R)) (out tape x a t c)
      last (read tape x a t c))
    (fit : offset (S I f) n i ≤ total (S I f) n R)

include terminal fit in
theorem continued_final (m : SavedLabel D) :
    Final (h.rel (answerAt (S I f) n i))
      (continued P I f n w R i z choose active slots dummy out feed l (saved D project m))
      (postTime P (S I f) n R i + last)
      (resumeWith I f D R n i w (select (S I f) n choose D project) active
        (fun x => slots (project x)) dummy read feed z l (some m)) := by
  unfold continued resumeWith
  dsimp only [Option.bind_some]
  apply Final.map
  unfold copySecond
  dsimp only [Option.bind_some]
  let x := (slots (project m.packet.memory) i l).getD dummy
  have law := post_live P (S I f) n R choose active i (KeyInjection.send I f n (feed x))
    z D project h fit m
  apply law.read
  · rfl
  · rfl
  intro p
  exact terminal _ _ _ _ _

theorem missing (E : Option (Bits (pairWidth F n)) → Operator C.memory) (he : E none = 0) :
    pull (resumeWith I f D R n i w (select (S I f) n choose D project) active
      (fun x => slots (project x)) dummy read feed z l none) E = 0 := by
  unfold resumeWith copySecond
  dsimp only [Option.bind_none,Option.getD_none]
  rw [pull_route,pull_continueWith,post_zero]
  exact (pull_constant none _).trans he

include terminal fit in
theorem full_final (t : Tape (S I f) n) (r : Bits w) :
    Final (h.rel 0) (full P I f n w R i (KeyInjection.layout (S I f) n i t).2
      choose active slots dummy out feed (binary _ r) (project D.initial))
      (ticks P I f n R i last)
      (fixed I f D R n i w (select (S I f) n choose D project) active
        (fun x => slots (project x)) dummy read feed t r) := by
  let u := (KeyInjection.layout (S I f) n i t).2
  have cut : boundary (S I f) n i < total (S I f) n R := by
    change boundary (S I f) n i + 1 + 1 ≤ total (S I f) n R at fit
    omega
  have a := begin_live P (S I f) n R choose active D project h i u cut
  intro test ht
  unfold full fixed ticks
  dsimp only
  rw [pull_continueWith,eval_bind]
  apply a
  · exact missing I f n w R i u choose active slots dummy feed (binary _ r) D project read _
      (by simp [ht])
  · simp [ht]
  intro m
  exact continued_final P I f n w R i u choose active slots dummy out last feed (binary _ r)
    D project read h terminal fit m test ht

end
end OwfCommit.ResponseSamplerClose
