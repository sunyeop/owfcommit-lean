import OwfCommit.Circuits.Frontier.Views
import OwfCommit.Circuits.Frontier.Simulation

/-!
# Joint graph views for a physical Frontier simulator

The real experiment uses the verifier's own wire logic. Only the
simulator's input and the real output are padded, using the same
isometry. The physical graph circuit is applied before any readout.
-/

namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction HamiltonianProtocol OutputChannel
open VerifierSimulation (TrueInput)
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm padding padding_apply embed_pos trace_embed isometry_distance)
open CircuitSimulatorTrace (Realizes wires embed)
open CircuitModel (SameChannel)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (schedule RoundFamily)
open InputSizedVerifier (native)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
set_option maxRecDepth 2400

variable (P : BitProtocol) (A : Device) (B : Algorithm) (n : ℕ) (X : TrueInput)

def graphReal : Instrument Unit X.privateDim :=
  SequentialVerifier.sequence (List.ofFn (SampledHonest.realRound Device.programs
    A P n X.vertices X.graph X.witness X.privateDim))

def graphViews : ReceiverViews where
  dim := 2^wires X.privateDim * X.referenceDim
  state b := if b then
      jointToOperator ((FrontierCircuit.Simulation.graph B n X.vertices X.graph X.privateDim).branch
        () (embed X.initial))
    else jointToOperator (embed ((graphReal P A n X).branch () X.initial))
  positive b := by
    cases b
    · exact jointToOperator_pos (embed_pos (Instrument.branch_pos _ _ X.initial_pos))
    · exact jointToOperator_pos (Instrument.branch_pos _ _ (embed_pos X.initial_pos))
  normalized b := by
    cases b
    · simp only [Bool.false_eq_true,ite_false,trace_jointToOperator,trace_embed]
      simpa only [Fintype.sum_unique,X.initial_trace] using
        (graphReal P A n X).sum_branch_trace X.initial
    · simp only [ite_true,trace_jointToOperator]
      simpa only [Fintype.sum_unique,trace_embed,X.initial_trace] using
        (FrontierCircuit.Simulation.graph B n X.vertices X.graph X.privateDim).sum_branch_trace
          (embed X.initial)

theorem graphViews_real :
    (graphViews P A B n X).state false =
      jointToOperator (embed ((graphReal P A n X).branch () X.initial)) := rfl

theorem graphViews_simulated :
    (graphViews P A B n X).state true =
      jointToOperator ((FrontierCircuit.Simulation.graph B n X.vertices X.graph X.privateDim).branch
        () (embed X.initial)) := rfl

variable (S : RoundFamily native) (M : Hardware)

/-- The compiled verifier acts identically on every joint operator,
including inputs entangled with any reference register. -/
theorem graphReal_exact (e : Device.Equivalent P A M) :
    SameChannel (graphReal P A n X)
      ((schedule native S).model.real M P n X.vertices X.graph X.witness X.privateDim) :=
  SameChannel.sequence _ _ (e n X.vertices X.graph X.witness X.privateDim)

theorem graphViews_eq (e : Device.Equivalent P A M)
    (h : Realizes (FrontierCircuit.Simulation.graph B n X.vertices X.graph X.privateDim)
      ((schedule native S).model.simulated M P n X.vertices X.graph X.privateDim)) :
    graphViews P A B n X =
      Channel.mapViews ((schedule native S).model.views P M M n X)
        (padding X.privateDim X.referenceDim) := by
  unfold graphViews Channel.mapViews
  congr 1
  funext b
  cases b
  · exact (congrArg (fun ρ => jointToOperator (embed ρ))
      (graphReal_exact P A n X S M e X.initial)).trans (padding_apply _).symm
  · exact (congrArg jointToOperator (h X.initial)).trans (padding_apply _).symm

theorem graph_distance_eq (e : Device.Equivalent P A M)
    (h : Realizes (FrontierCircuit.Simulation.graph B n X.vertices X.graph X.privateDim)
      ((schedule native S).model.simulated M P n X.vertices X.graph X.privateDim)) :
    (graphViews P A B n X).traceDistance =
      ((schedule native S).model.views P M M n X).traceDistance := by
  rw [graphViews_eq P A B n X S M e h]
  exact isometry_distance _ _ _

end
end OwfCommit.TranscriptCircuit
