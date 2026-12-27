import OwfCommit.Circuits.Adaptive.CapacityEdge
import OwfCommit.Circuits.Interactions.ReachBoundCore

/-!
# The complete measured round on the adaptive source

The same public monitor records the challenge and the final raw word
on top of the exchange trace. The bound applies to both honest openings,
including aborts and every branch of the rank sampler.
-/
namespace OwfCommit.AdaptiveVerifier.Log
open ClassicalInteraction GuessCircuitCost MatrixGuess VerifiedSimulation
open HamiltonianProtocol AdaptiveVerifierProgram TranscriptBridge TranscriptBuffer
open CircuitContinuation (Verifier)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open VerifierQuerySize (traceLimit)
open CircuitModel.NandVerifier.Reach (answerLimit cycle_length full_length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.permutationBranches
  OwfCommit.VerifiedSimulation.Replies.failure OwfCommit.VerifiedSimulation.Replies.restrict
  from OwfCommit.Simulation.VerifiedSimulation

variable (V : Verifier) (J : Round) {P : BitProtocol} (E : Protocol P) (U : ℕ)

def limit := answerLimit E J (traceLimit U (V.cap J.size) (P.rounds J.n))
def terminalCost := 10 + 2 * limit V J E U
def roundBudget := entries J.h * (P.rounds J.n * Log.cost V J U) + (10 + terminalCost V J E U)

local notation "W₀" => V.wire P J

theorem reply (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : HistoryFlag J)
    (saved : Saved V J P U t.1) :
    Within (d := J.d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.measuredReply
      ((watch δ W₀).replies J.graph) guess C tapes t) true (10+terminalCost V J E U) := by
  have stopped := Within.one ((W₀).abortView t.1) (fun _ => Event.abort) ()
    (s := terminalCost V J E U) (by
      rw [packet_length,show payload .abort = 0 from rfl,terminalCost]
      omega)
  have delivered (w : Message) (h : w.length ≤ limit V J E U) :=
    Within.one ((W₀).deliver t.1 w) (fun _ => Event.deliver w) ()
      (s := terminalCost V J E U) (by rw [packet_length,payload,terminalCost]; omega)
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
      ((watch δ W₀).replies J.graph) guess C tapes G) true (roundBudget V J E U) := by
  let engine := (W₀).pre.engine guess.isNone
  have saved : Saved V J P U (History.start J.h) :=
    ⟨fun _ => RoundScheduleTraffic.empty,by simp [History.start]⟩
  have tree := tree V J guard (engine.plan C tapes).retained
    (fun i => G ((edgeOrder J.h).get i)) (List.finRange (entries J.h))
    (History.start J.h,false) saved _ true (reply V J E U guess C tapes)
  rw [List.length_finRange] at tree
  exact tree

private theorem parts (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    Within (d := J.d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((watch δ W₀).replies J.graph) J.graph C π b) true (roundBudget V J E U) := by
  let T := PMF.uniformOfFintype (TapeVector P J.n J.h)
  cases b
  · exact Within.mix T (fun t => trial V J E U guard (some π) Finset.univ
      (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ t) (relabelGraph π J.graph))
  · exact Within.mix T (fun t => trial V J E U guard none (relabelCycle π C)
      (OwfCommit.VerifiedSimulation.Replies.restrict (relabelCycle π C) t)
      (relabelGraph π J.graph))

private theorem atPermutation (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) :
    Within (d := J.d) (fun _ δ => ((watch δ W₀).replies J.graph).honestAtPermutation
      J.graph C valid inside π) () (roundBudget V J E U) := by
  refine Within.collect (parts V J E U guard C π) ?_
  intro m δ r σ
  rw [Replies.honestAtPermutation,InstrumentCollection.collect_branch]

theorem honest (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Within (d := J.d) (fun _ δ => ((watch δ W₀).replies J.graph).sampledHonestInstrument
      J.graph C valid inside) () (roundBudget V J E U) :=
  Within.mix (PermutationDecoder.fromBits J.h J.n) (atPermutation V J E U guard C valid inside)

end
end OwfCommit.AdaptiveVerifier.Log
