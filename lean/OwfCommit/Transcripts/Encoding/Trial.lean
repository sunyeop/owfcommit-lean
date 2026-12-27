import OwfCommit.Transcripts.Encoding.Edge
import OwfCommit.Circuits.Interactions.ReachBoundCore

/-!
# Challenge, delivery and abort records

The final raw response is bounded using the honest opening algorithm's
clock on actual recorded histories. It may disclose the openings of the
cycle or the whole graph. Every successful or aborted branch is covered.
-/
namespace OwfCommit.TranscriptBuffer.Trial
open ClassicalInteraction GuessCircuitCost MatrixGuess VerifiedSimulation
open HamiltonianProtocol AdaptiveVerifierProgram TranscriptBridge
open CircuitModel (Interface)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open VerifierQuerySize (traceLimit)
open CircuitModel.NandVerifier.Reach (answerLimit cycle_length full_length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.permutationBranches
  OwfCommit.VerifiedSimulation.Replies.failure OwfCommit.VerifiedSimulation.Replies.restrict
  from OwfCommit.Simulation.VerifiedSimulation

variable (A : Interface) (J : Round) {P : BitProtocol} (E : Protocol P) (U : ℕ)

def limit := answerLimit E J (traceLimit U (A.cap J.n) (P.rounds J.n))
def terminalCost := 10 + 2 * limit A J E U
def cost := entries J.h * (P.rounds J.n * Edge.cost A J U) + (10 + terminalCost A J E U)

local notation "W₀" => A.wire P J

theorem reply (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : Edge.HistoryFlag J)
    (saved : Edge.Saved A J P U t.1) :
    Within (d := J.d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.measuredReply
      ((watch δ W₀).replies J.graph) guess C tapes t) true (10+terminalCost A J E U) := by
  have stopped := Within.one ((W₀).abortView t.1) (fun _ => Event.abort) ()
    (s := terminalCost A J E U) (by
      rw [packet_length,show payload .abort = 0 from rfl,terminalCost]
      omega)
  have delivered (w : Message) (h : w.length ≤ limit A J E U) :=
    Within.one ((W₀).deliver t.1 w) (fun _ => Event.deliver w) ()
      (s := terminalCost A J E U) (by rw [packet_length,payload,terminalCost]; omega)
  let failed : Family Unit J.d := fun m _ => OwfCommit.VerifiedSimulation.Replies.failure (J.d*m)
  cases ha : t.2
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,Bool.false_eq_true,ite_false]
    refine Within.bind (s := 10) (fun o => Within.one ((W₀).pre.challenge t.1)
      Event.challenge o (by rw [packet_length,show payload (.challenge o) = 0 from rfl])) ?_
    intro o
    cases guess <;> rcases o with _ | (_ | _)
    · exact Within.miss (fun _ δ => (watch δ W₀).abortView t.1)
    · exact Within.miss failed
    · exact Within.hit (delivered (cycleMessage P J C tapes t.1)
        (cycle_length E (J := J) saved C tapes))
    · exact Within.hit stopped
    · rename_i π
      exact Within.hit (delivered (fullMessage P J π C tapes t.1)
        (full_length E (J := J) saved π C tapes))
    · exact Within.miss failed
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,ite_true]
    cases guess
    · exact Within.miss (fun _ δ => (watch δ W₀).abortView t.1)
    · exact (Within.hit stopped).mono (Nat.le_add_left ..)

variable (guard : Guard P J.n U)
include guard

theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    Within (d := J.d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.measuredTrial
      ((watch δ W₀).replies J.graph) guess C tapes G) true (cost A J E U) := by
  let engine := (W₀).pre.engine guess.isNone
  have saved : Edge.Saved A J P U (History.start J.h) :=
    ⟨fun _ => RoundScheduleTraffic.empty,by simp [History.start]⟩
  have tree := Edge.tree A J guard (engine.plan C tapes).retained
    (fun i => G ((edgeOrder J.h).get i)) (List.finRange (entries J.h))
    (History.start J.h,false) saved _ true (reply A J E U guess C tapes)
  rw [List.length_finRange] at tree
  exact tree

private theorem parts (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    Within (d := J.d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((watch δ W₀).replies J.graph) J.graph C π b) true (cost A J E U) := by
  let T := PMF.uniformOfFintype (TapeVector P J.n J.h)
  cases b
  · exact Within.mix T (fun t => trial A J E U guard (some π) Finset.univ
      (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ t) (relabelGraph π J.graph))
  · exact Within.mix T (fun t => trial A J E U guard none (relabelCycle π C)
      (OwfCommit.VerifiedSimulation.Replies.restrict (relabelCycle π C) t)
      (relabelGraph π J.graph))

private theorem atPermutation (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) :
    Within (d := J.d) (fun _ δ => ((watch δ W₀).replies J.graph).honestAtPermutation
      J.graph C valid inside π) () (cost A J E U) := by
  refine Within.collect (parts A J E U guard C π) ?_
  intro m δ r σ
  rw [Replies.honestAtPermutation,InstrumentCollection.collect_branch]

theorem honest (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Within (d := J.d) (fun _ δ => ((watch δ W₀).replies J.graph).sampledHonestInstrument
      J.graph C valid inside) () (cost A J E U) :=
  Within.mix (PermutationDecoder.fromBits J.h J.n) (atPermutation A J E U guard C valid inside)

end
end OwfCommit.TranscriptBuffer.Trial
