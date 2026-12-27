import OwfCommit.Circuits.GateLists.AlphabetTrace
import OwfCommit.Simulation.SampledHonest

/-!
# Invariance of the sampled honest round under a change of message bound

The interfaces must issue the same physical calls on every round query
and agree on the measured action when a call succeeds. They may reserve
different public message sets. The joint output equality below holds on
all operators and for every reference dimension, without postselection.
-/
namespace OwfCommit.CircuitAlphabet

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open MatrixGuess VerifiedSimulation CircuitModel AdaptiveVerifierQuery
open AdaptiveVerifierProgram (request)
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

def programs : NativePrograms where
  Verifier := Interface
  round A P n h g d i := A.verifier P ⟨n,h,g,d,i⟩

namespace Agree

variable {A B : Interface} (H : Agree A B) (P : BitProtocol) (J : Round) {r : ℕ}
include H

local notation "left" => (A.verifier P J).replies J.graph
local notation "right" => (B.verifier P J).replies J.graph

theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Context J) :
    OwfCommit.VerifiedSimulation.Replies.measuredReply left guess C tapes hist =
    OwfCommit.VerifiedSimulation.Replies.measuredReply right guess C tapes hist := by
  have abort : (left).abortView hist.1 = (right).abortView hist.1 :=
    H.terminal (request J hist.1 .abort)
  have challenge : (A.verifier P J).pre.challenge hist.1 = (B.verifier P J).pre.challenge hist.1 :=
    H.challenge (request J hist.1 .challenge)
  have deliver : (A.verifier P J).deliver hist.1 = (B.verifier P J).deliver hist.1 :=
    funext fun m => H.terminal (request J hist.1 (.deliver m))
  have full (π : Relabeling J.h) : (left).full π C tapes hist.1 = (right).full π C tapes hist.1 :=
    congrFun deliver _
  have cycle : (left).cycle C tapes hist.1 = (right).cycle C tapes hist.1 :=
    congrFun deliver _
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,abort,challenge,full,cycle]

theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (g : Graph J.h) (z : Bool) (ρ : JointOperator J.d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial left guess C tapes g).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial right guess C tapes g).branch z ρ := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact H.tree P J _ _ _ _ _ _ z ρ (fun hist σ => by rw [H.close P J guess C tapes hist])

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

theorem realRound (C : Cycle J.h) (ρ : JointOperator J.d r) :
    (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i).branch () ρ =
    (SampledHonest.realRound programs B P J.n J.h J.graph C J.d J.i).branch () ρ := by
  unfold SampledHonest.realRound
  split
  · rename_i valid
    exact H.sampled P J C valid.1 valid.2 ρ
  · rfl

end Agree

theorem realRound (A B : Interface)
    (load : ∀ q : Query, A.load q.round.size q.round.d q.encode =
      B.load q.round.size q.round.d q.encode)
    (measure : ∀ (q : Query) (W : Port q.round.d),
      A.load q.round.size q.round.d q.encode = some W →
      (A.retime q.round.size).measure q W = (B.retime q.round.size).measure q W)
    (P : BitProtocol) (J : Round) (C : Cycle J.h) {r : ℕ} (ρ : JointOperator J.d r) :
    (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i).branch () ρ =
    (SampledHonest.realRound programs B P J.n J.h J.graph C J.d J.i).branch () ρ :=
  (show Agree A B from ⟨load,measure⟩).realRound P J C ρ

end
end OwfCommit.CircuitAlphabet
