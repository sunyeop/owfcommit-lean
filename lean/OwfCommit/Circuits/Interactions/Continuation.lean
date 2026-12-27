import OwfCommit.Circuits.Interactions.ContinuationTrace
import OwfCommit.Circuits.Participants.RoundCongruence

/-!
# Exact replacement of the verifier in an honest interaction

The two implementations need only agree under report-dependent operations
at individual queries. This yields equality even for a fixed honest
permutation, opening tapes, challenge guess and branch. Averaging the
tapes and permutation gives equality of channels on every joint input.
-/
namespace OwfCommit.CircuitContinuation

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open MatrixGuess VerifiedSimulation CircuitModel AdaptiveVerifierQuery
open AdaptiveVerifierProgram (request)
open CircuitAlphabet (Context)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2800

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation

namespace Matches

variable {A : Verifier} {B : Interface} (H : Matches A B) (P : BitProtocol) (J : Round) {r : ℕ}
include H

local notation "left" => (A.wire P J).replies J.graph
local notation "right" => (B.verifier P J).replies J.graph

theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Context J) (z : Bool) (ρ : JointOperator J.d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply left guess C tapes hist).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.measuredReply right guess C tapes hist).branch z ρ := by
  have abort (σ : JointOperator J.d r) :
      ((left).abortView hist.1).branch () σ = ((right).abortView hist.1).branch () σ :=
    H.terminal (request J hist.1 .abort) σ
  have challenge (c : Option Bool) :
      ((A.wire P J).pre.challenge hist.1).branch c ρ =
      ((B.verifier P J).pre.challenge hist.1).branch c ρ :=
    H.challenge (request J hist.1 .challenge) c ρ
  have deliver : ∀ m (σ : JointOperator J.d r),
      ((A.wire P J).deliver hist.1 m).branch () σ =
      ((B.verifier P J).deliver hist.1 m).branch () σ :=
    fun m σ => H.terminal (request J hist.1 (.deliver m)) σ
  have full (π : Relabeling J.h) (σ : JointOperator J.d r) :
      ((left).full π C tapes hist.1).branch () σ = ((right).full π C tapes hist.1).branch () σ :=
    deliver _ σ
  have cycle (σ : JointOperator J.d r) :
      ((left).cycle C tapes hist.1).branch () σ = ((right).cycle C tapes hist.1).branch () σ :=
    deliver _ σ
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply]
  split
  · cases guess <;> simp only [mark_branch,abort]
  · rw [thenBranch_branch,thenBranch_branch]
    apply Finset.sum_congr rfl
    intro c _
    rcases c with _ | (_ | _) <;> cases guess <;>
      simp only [mark_branch,challenge,abort,full,cycle]

theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (g : Graph J.h) (z : Bool) (ρ : JointOperator J.d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial left guess C tapes g).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial right guess C tapes g).branch z ρ := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact H.tree P J _ _ _ _ _ _ z ρ (fun hist σ => H.close P J guess C tapes hist z σ)

/-- Fix the same permutation on both sides before selecting the challenge
branch. This also includes the sender tapes retained for the opening. -/
theorem permutation (C : Cycle J.h) (π : Relabeling J.h) (b z : Bool)
    (ρ : JointOperator J.d r) :
    (OwfCommit.VerifiedSimulation.Replies.permutationBranches left J.graph C π b).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.permutationBranches right J.graph C π b).branch z ρ := by
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle,mix_branch,H.trial P J]

theorem honest (C : Cycle J.h) (good : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) (ρ : JointOperator J.d r) :
    ((left).honestAtPermutation J.graph C good inside π).branch () ρ =
    ((right).honestAtPermutation J.graph C good inside π).branch () ρ := by
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch,H.permutation P J]

theorem sampled (C : Cycle J.h) (good : IsCycle C) (inside : Contains J.graph C)
    (ρ : JointOperator J.d r) :
    ((left).sampledHonestInstrument J.graph C good inside).branch () ρ =
    ((right).sampledHonestInstrument J.graph C good inside).branch () ρ := by
  simp only [Replies.sampledHonestInstrument,mix_branch,H.honest P J]

theorem realRound (C : Cycle J.h) :
    SameChannel (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound CircuitAlphabet.programs B P J.n J.h J.graph C J.d J.i) := by
  intro r ρ
  unfold SampledHonest.realRound
  split
  · rename_i valid
    exact H.sampled P J C valid.1 valid.2 ρ
  · rfl

end Matches
end
end OwfCommit.CircuitContinuation
