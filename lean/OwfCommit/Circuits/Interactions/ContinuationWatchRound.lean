import OwfCommit.Circuits.Interactions.ContinuationWatchTrace

/-!
# Complete observed rounds of the adaptive verifier

The challenge outcome is logged before the conditional terminal action.
This includes a missing or malformed challenge. A prior commitment abort
instead uses only the abort action. The proof compares each branch for
both guesses and both final flags before combining honest branches.
-/
namespace OwfCommit.CircuitContinuation

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open MatrixGuess VerifiedSimulation CircuitModel AdaptiveVerifierQuery
open AdaptiveVerifierProgram (request)
open CircuitAlphabet (Context)
open TranscriptBridge (Update Event monitor monitor_branch watch observed observed_round)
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

namespace Watch

variable {A : Verifier} {B : Interface} (H : Matches A B) {m r : ℕ} (δ : Update m)
  (P : BitProtocol) (J : Round)
include H

local notation "left" => (watch δ (A.wire P J)).replies J.graph
local notation "right" => (watch δ (B.verifier P J)).replies J.graph

theorem terminal (q : Query) (e : Event) (ρ : JointOperator (q.round.d*m) r) :
    (monitor (fun _ => δ e) (A.terminal q)).branch () ρ =
    (monitor (fun _ => δ e) ((B.retime q.round.size).terminal q)).branch () ρ := by
  rw [monitor_branch,monitor_branch]
  simp only [H.terminal q]

theorem challenge (q : Query) (c : Option Bool) (ρ : JointOperator (q.round.d*m) r) :
    (monitor (fun b => δ (.challenge b)) (A.challenge q)).branch c ρ =
    (monitor (fun b => δ (.challenge b)) ((B.retime q.round.size).challenge q)).branch c ρ := by
  rw [monitor_branch,monitor_branch]
  simp only [H.challenge q]

theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Context J) (z : Bool) (ρ : JointOperator (J.d*m) r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply left guess C tapes hist).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.measuredReply right guess C tapes hist).branch z ρ := by
  have abort (σ : JointOperator (J.d*m) r) :
      ((left).abortView hist.1).branch () σ = ((right).abortView hist.1).branch () σ :=
    terminal H δ (request J hist.1 .abort) .abort σ
  have challenge (c : Option Bool) :
      ((watch δ (A.wire P J)).pre.challenge hist.1).branch c ρ =
      ((watch δ (B.verifier P J)).pre.challenge hist.1).branch c ρ :=
    Watch.challenge H δ (request J hist.1 .challenge) c ρ
  have deliver : ∀ w (σ : JointOperator (J.d*m) r),
      ((watch δ (A.wire P J)).deliver hist.1 w).branch () σ =
      ((watch δ (B.verifier P J)).deliver hist.1 w).branch () σ :=
    fun w σ => terminal H δ (request J hist.1 (.deliver w)) (.deliver w) σ
  have full (π : Relabeling J.h) (σ : JointOperator (J.d*m) r) :
      ((left).full π C tapes hist.1).branch () σ = ((right).full π C tapes hist.1).branch () σ :=
    deliver _ σ
  have cycle (σ : JointOperator (J.d*m) r) :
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
    (tapes : CycleTapes P J.n C) (g : Graph J.h) (z : Bool) (ρ : JointOperator (J.d*m) r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial left guess C tapes g).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial right guess C tapes g).branch z ρ := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact tree H δ P J _ _ _ _ _ _ z ρ (fun hist σ => close H δ P J guess C tapes hist z σ)

/-- Fix the same permutation on both sides before selecting the challenge
branch. This also includes the sender tapes retained for the opening. -/
theorem permutation (C : Cycle J.h) (π : Relabeling J.h) (b z : Bool)
    (ρ : JointOperator (J.d*m) r) :
    (OwfCommit.VerifiedSimulation.Replies.permutationBranches left J.graph C π b).branch z ρ =
    (OwfCommit.VerifiedSimulation.Replies.permutationBranches right J.graph C π b).branch z ρ := by
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle,mix_branch,trial H δ P J]

theorem honest (C : Cycle J.h) (good : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) (ρ : JointOperator (J.d*m) r) :
    ((left).honestAtPermutation J.graph C good inside π).branch () ρ =
    ((right).honestAtPermutation J.graph C good inside π).branch () ρ := by
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch,permutation H δ P J]

theorem sampled (C : Cycle J.h) (good : IsCycle C) (inside : Contains J.graph C)
    (ρ : JointOperator (J.d*m) r) :
    ((left).sampledHonestInstrument J.graph C good inside).branch () ρ =
    ((right).sampledHonestInstrument J.graph C good inside).branch () ρ := by
  simp only [Replies.sampledHonestInstrument,mix_branch,honest H δ P J]

theorem realRound (C : Cycle J.h) :
    SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs programs)
        (observed programs A J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs CircuitAlphabet.programs)
        (observed CircuitAlphabet.programs B J.d δ) P J.n J.h J.graph C (J.d*m) J.i) := by
  intro r ρ
  unfold SampledHonest.realRound
  rw [observed_round,observed_round]
  split
  · rename_i valid
    exact sampled H δ P J C valid.1 valid.2 ρ
  · rfl

end Watch
end
end OwfCommit.CircuitContinuation
