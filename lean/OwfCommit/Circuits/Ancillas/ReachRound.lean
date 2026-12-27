import OwfCommit.Circuits.Ancillas.ReachTrace

/-!
# Equality before discarding the log

The challenge, both opening packets and abort are covered by the same
local bound. Each branch carries its actual event to the common update.
The resulting sampled instruments coincide, including their Kraus data.
-/
namespace OwfCommit.FreshAncilla.Reach

open ClassicalInteraction GuessCircuitCost MatrixGuess InstrumentComposition
open HamiltonianProtocol VerifiedSimulation
open CircuitModel (NandVerifier)
open CircuitModel.NandVerifier.Reach (request_length phaseLimit delivery_length
  cycle_length full_length)
open TranscriptBridge (Update watch monitor)
open TranscriptBridge.Terminal.Reach (budget)
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open RoundScheduleTraffic (Guard empty)
open HonestImplementationTiming (Protocol)
open VerifierQuerySize (traceLimit)
open TranscriptBuffer
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 2800

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation
open private OwfCommit.CompactVerifier.collect_congr from OwfCommit.Protocol.Traffic.CompactVerifier

variable {P : BitProtocol} {u m : ℕ} (A : NandVerifier) (J : Round)
  (E : Protocol P) (guard : Guard P J.n u)
  (le : budget (A.logic.denote.retime J.size) J E u ≤ A.limit J.size)
  (δ : Update m)

local notation "R" => A.logic.denote.retime J.size
local notation "raw" => watch δ (A.logic.denote.verifier P J)
local notation "bounded" => watch δ (A.denote.verifier P J)
local notation "left" => (raw).replies J.graph
local notation "right" => (bounded).replies J.graph

include le

private theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : Edge.HistoryFlag J) (saved : Edge.Saved R J P u t.1) :
    OwfCommit.VerifiedSimulation.Replies.measuredReply left guess C tapes t =
    OwfCommit.VerifiedSimulation.Replies.measuredReply right guess C tapes t := by
  let l := phaseLimit J u (traceLimit u ((R).cap J.n) (P.rounds J.n)) (Trial.limit R J E u)
  have low : 2 ≤ l := by unfold l phaseLimit; omega
  have abort : (left).abortView t.1 = (right).abortView t.1 :=
    congrArg (monitor (fun _ => δ .abort)) (A.fit_terminal (request J t.1 .abort)
      ((request_length (J := J) (p := .abort) saved low).trans le))
  have challenge : (raw).pre.challenge t.1 = (bounded).pre.challenge t.1 :=
    congrArg (monitor (fun b => δ (.challenge b))) (A.fit_challenge (request J t.1 .challenge)
      ((request_length (J := J) (p := .challenge) saved low).trans le))
  have send (y : Message) (bound : y.length ≤ Trial.limit R J E u) :
      (raw).deliver t.1 y = (bounded).deliver t.1 y :=
    congrArg (monitor (fun _ => δ (.deliver y))) (A.fit_terminal (request J t.1 (.deliver y))
      ((request_length (J := J) (p := .deliver y) saved (delivery_length bound J _ _)).trans le))
  have full (π : Relabeling J.h) : (left).full π C tapes t.1 = (right).full π C tapes t.1 :=
    send (fullMessage P J π C tapes t.1) (full_length E (J := J) saved π C tapes)
  have cycle : (left).cycle C tapes t.1 = (right).cycle C tapes t.1 :=
    send (cycleMessage P J C tapes t.1) (cycle_length E (J := J) saved C tapes)
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,abort,challenge,full,cycle]

include guard

private theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    OwfCommit.VerifiedSimulation.Replies.measuredTrial left guess C tapes G =
    OwfCommit.VerifiedSimulation.Replies.measuredTrial right guess C tapes G := by
  have saved : Edge.Saved R J P u (History.start J.h) :=
    ⟨fun _ => empty,by simp [History.start]⟩
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact tree A J E guard le δ _ _ _ (History.start J.h,false) saved _ _
    (close A J E le δ guess C tapes)

theorem sampled (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    (left).sampledHonestInstrument J.graph C valid inside =
    (right).sampledHonestInstrument J.graph C valid inside := by
  unfold Replies.sampledHonestInstrument
  apply congrArg (mix (PermutationDecoder.fromBits J.h J.n))
  funext π
  unfold Replies.honestAtPermutation
  apply OwfCommit.CompactVerifier.collect_congr
  funext b
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle,trial A J E guard le δ]

end
end OwfCommit.FreshAncilla.Reach
