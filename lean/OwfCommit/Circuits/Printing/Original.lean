import OwfCommit.Circuits.Printing.ProgramView
import OwfCommit.Circuits.Ancillas.ReachPublic

/-!
# A finite verifier with the original input-sized semantics

For every length-uniform verifier, one finite program implements its
actions on all requests. In particular the packet check is done inside
this program. The comparison on the right uses the original native
semantics without an external packet check.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol VerifiedSimulation
open CircuitModel (SameChannel machine machine_verifier)
open SharedOpeningProgram (Hardware)
open InputSizedVerifier (native)
open TranscriptBridge (Update observed_round)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200

local notation "A" => CircuitContinuation.programs
local notation "B" => CircuitAlphabet.programs

/--
Compare the observed real-round channels for every graph, witness cycle
and finite event update rule. The finite verifier runs under its native
input-sized semantics.
-/
def Sessions (V : Verifier) (P : BitProtocol) (N : Hardware) : Prop :=
  ∀ (J : Round) (C : Cycle J.h) {m : ℕ} (δ : Update m),
    SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs A)
        (TranscriptBridge.observed A V.port J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs native)
        (TranscriptBridge.observed native N J.d δ) P J.n J.h J.graph C (J.d*m) J.i)

theorem original (N : Hardware) (P : BitProtocol) (J : Round) (C : Cycle J.h)
    {m : ℕ} (δ : Update m) :
    SampledHonest.realRound (TranscriptBridge.programs B)
      (TranscriptBridge.observed B (machine N) J.d δ) P J.n J.h J.graph C (J.d*m) J.i =
    SampledHonest.realRound (TranscriptBridge.programs native)
      (TranscriptBridge.observed native N J.d δ) P J.n J.h J.graph C (J.d*m) J.i := by
  have step : CircuitAlphabet.programs.round (machine N) P J.n J.h J.graph J.d J.i =
      native.round N P J.n J.h J.graph J.d J.i := machine_verifier N P J
  unfold SampledHonest.realRound
  rw [observed_round,observed_round,step]

/--
Choose one finite verifier that handles the request guard internally. It
matches the circuit on all calls and observed sessions of every commitment
protocol.
-/
theorem unguarded (V : Verifier) :
    ∃ N : Hardware, CircuitContinuation.Matches V.port (machine N) ∧ ∀ P, V.Sessions P N := by
  let T := guarded V.adaptive.hardware V.coefficient V.degree
  have e : CircuitContinuation.Matches V.port (machine T.toHardware) := by
    intro q
    rw [← AdaptiveVerifier.agree_act T.correct q]
    exact V.to_program.matching q
  refine ⟨T.toHardware,e,?_⟩
  intro P J C m δ
  rw [← original]
  exact CircuitContinuation.Watch.realRound e δ P J C

end
end OwfCommit.PrintedCircuit.Static.Verifier
