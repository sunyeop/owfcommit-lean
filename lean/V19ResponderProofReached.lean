import V19ResponderProofTravel
import V19ResponderProofClose

/-! Restrict every source and mask call to an actual member of the physical transcript tree. -/
namespace OwfCommit.V19ResponderProofReached

open ClassicalInteraction V19FlowProofPlan V19ResponderProofLocal
open V19ResponderProofLink
open V19ResponderProofEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening V19PrivateStopping
open V19HeavyParentInstrument V19PropagateProof V19UniformCollision
open TwoPhaseCommitment (Schedule)
open V19KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofDriver
open V19BranchExecution V19FirstHitContinuation
open private OwfCommit.V19UniformCollision.replyTo OwfCommit.V19UniformCollision.routeStep
  OwfCommit.V19UniformCollision.arrivalRoute OwfCommit.V19UniformCollision.maskCode
  OwfCommit.V19UniformCollision.stepCode OwfCommit.V19UniformCollision.nativeStep from V19UniformCollision
open NativeTargetHash V19PublicKey
open V19ResponderProofRoute V19ResponderProofRound V19ResponderProofSequence V19ResponderProofPost
open V19ResponderProofTrial (pairWidth)
open V19ResponderProofBranch (Choose)
open V19ResponderProofCopy (resumeWith fixed)
open V19UniformCollisionBackend (Terminal)
open V19FairTapeMachine (append)
open V19PreKeyExecution (boundary)
open PermutationDecoder (binary)
open private OwfCommit.V19OrderedArrival.answer_fits from V19OrderedArrival
open V19ResponderProofClose (Output continued full ticks missing)
open V19ResponderProofTree (SavedAt)

variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    {b : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily b) (n w : ℕ)
    (R : PublicStop.Rule)
private abbrev S := V19Grid.schedule I.wire f

variable (i : Fin ((S I f).copies.count n)) (z : Rest (S I f) n i)
    (choose : Select (S I f) n M) (active : Active (S I f) n)
    (slots : M → Fin ((S I f).copies.count n) → V19RecordedRun.Slots F n (2^w))
    (dummy : Bits (F.width n)) (out : Output I f n C d k) (last : ℕ)
    (feed : Choose F n) (l : Fin (2^w))

variable (D : Recording C) (project : D.Memory → M) (read : Terminal I f C n)
    (h : V19ResponderProofReach.Ready P D project (S I f) n R (total (S I f) n R))
    (terminal : ∀ tape x a t c, Final (h.rel (total (S I f) n R)) (out tape x a t c)
      last (read tape x a t c))
    (normal : (S I f).normal n = true)
    (fit : offset (S I f) n i ≤ total (S I f) n R)

include terminal normal fit in
theorem continued_final (m : SavedLabel D)
    (seen : SavedAt D (S I f) n R (inject (S I f) n i (fun _ => false) z) (boundary (S I f) n i) m) :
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
  have law := V19ResponderProofTravel.post_live P (S I f) n R choose active i (V19KeyInjection.send I f n (feed x))
    z D project h normal fit m seen
  apply law.read
  · rfl
  · rfl
  intro p
  exact terminal _ _ _ _ _

include terminal normal fit in
theorem full_final (t : Tape (S I f) n) (r : Bits w) :
    Final (h.rel 0) (full P I f n w R i (V19KeyInjection.layout (S I f) n i t).2
      choose active slots dummy out feed (binary _ r) (project D.initial))
      (ticks P I f n R i last)
      (fixed I f D R n i w (select (S I f) n choose D project) active
        (fun x => slots (project x)) dummy read feed t r) := by
  let u := (V19KeyInjection.layout (S I f) n i t).2
  have cut : boundary (S I f) n i < total (S I f) n R := by
    change boundary (S I f) n i + 1 + 1 ≤ total (S I f) n R at fit
    omega
  have a := V19ResponderProofTravel.begin_live P (S I f) n R choose active D project h i u cut
  intro test ht
  unfold full fixed ticks
  dsimp only
  rw [pull_continueWith,eval_bind]
  apply a
  · exact missing I f n w R i u choose active slots dummy feed (binary _ r) D project read _
      (by simp [ht])
  · simp [ht]
  intro m hm
  exact continued_final P I f n w R i u choose active slots dummy out last feed (binary _ r)
    D project read h terminal normal fit m hm test ht


end
end OwfCommit.V19ResponderProofReached

