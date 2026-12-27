import OwfCommit.Circuits.Interactions.ReachTraceTree
import OwfCommit.Protocol.Traffic.CompactVerifier

/-!
# The challenge, response and bounded permutation sampling

The final operation is compared only for a saved history and one of
the two actual responses, or the abort query. No assumption constrains
the action on arbitrary oversized deliveries.
-/
namespace OwfCommit.CircuitModel.NandVerifier.Covers

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open MatrixGuess VerifiedSimulation
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierTree (fullMessage cycleMessage)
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
open private OwfCommit.CompactVerifier.collect_congr from OwfCommit.Protocol.Traffic.CompactVerifier

variable {A : NandVerifier} {P : BitProtocol} {U : ℕ → ℕ} (H : A.Covers P U) (J : Round)
include H

local notation "raw" => (A.logic.denote.verifier P J).replies J.graph
local notation "bounded" => (A.denote.verifier P J).replies J.graph

theorem close_eq (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Recorded J) (saved : A.Saved P U J hist.1) :
    OwfCommit.VerifiedSimulation.Replies.measuredReply raw guess C tapes hist =
    OwfCommit.VerifiedSimulation.Replies.measuredReply bounded guess C tapes hist := by
  have abort : (raw).abortView hist.1 = (bounded).abortView hist.1 :=
    A.fit_terminal (request J hist.1 .abort) (H.abort J hist.1 saved)
  have challenge : (A.logic.denote.verifier P J).pre.challenge hist.1 =
      (A.denote.verifier P J).pre.challenge hist.1 :=
    A.fit_challenge (request J hist.1 .challenge) (H.challenge J hist.1 saved)
  have full (π : Relabeling J.h) : (raw).full π C tapes hist.1 = (bounded).full π C tapes hist.1 :=
    A.fit_terminal (request J hist.1 (.deliver (fullMessage P J π C tapes hist.1)))
      (H.full J hist.1 saved π C tapes)
  have cycle : (raw).cycle C tapes hist.1 = (bounded).cycle C tapes hist.1 :=
    A.fit_terminal (request J hist.1 (.deliver (cycleMessage P J C tapes hist.1)))
      (H.cycle J hist.1 saved C tapes)
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,abort,challenge,full,cycle]

theorem trial_eq (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (g : Graph J.h) :
    OwfCommit.VerifiedSimulation.Replies.measuredTrial raw guess C tapes g =
    OwfCommit.VerifiedSimulation.Replies.measuredTrial bounded guess C tapes g := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact H.tree_eq J _ _ _ (History.start J.h,false) (saved_start A P U J)
    _ _ (H.close_eq J guess C tapes)

theorem permutation_eq (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    OwfCommit.VerifiedSimulation.Replies.permutationBranches raw J.graph C π b =
    OwfCommit.VerifiedSimulation.Replies.permutationBranches bounded J.graph C π b := by
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle,H.trial_eq J]

theorem sampled_eq (C : Cycle J.h) (good : IsCycle C) (inside : Contains J.graph C) :
    (raw).sampledHonestInstrument J.graph C good inside =
    (bounded).sampledHonestInstrument J.graph C good inside := by
  unfold Replies.sampledHonestInstrument
  apply congrArg (mix (PermutationDecoder.fromBits J.h J.n))
  funext π
  unfold Replies.honestAtPermutation
  exact OwfCommit.CompactVerifier.collect_congr _ _ (funext (H.permutation_eq J C π)) _ _

end
end OwfCommit.CircuitModel.NandVerifier.Covers
