import OwfCommit.Circuits.Ancillas.Install
import OwfCommit.Circuits.Interactions.ContinuationWatchSource

/-!
# Recording public events across calls with temporary qubits

An observer updates a finite register after each public event, including an
abort. Each verifier call starts with clean work qubits. Compiling the call
preserves the joint channel on the private and observer registers even in the
presence of a reference.
-/
namespace OwfCommit.FreshAncilla

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol GuessCircuitCost
open CircuitModel (SameChannel)
open FrontierCircuit (Device)
open FrontierCircuit.Simulation (Physical physical)
open InputSizedVerifier (native)
open SZKApproximateRepeats (RoundFamily)
open SharedOpeningProgram (Hardware)
open CircuitSimulator (Implementation Algorithm)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 3100

def programs : NativePrograms where
  Verifier := Family
  round A P n h g d i := A.verifier.wire P ⟨n,h,g,d,i⟩

variable (P : BitProtocol)

section
variable {m : ℕ} (A : Family)

/--
The observed adaptive round and the observed device round realize the same
channel for each graph, witness cycle and update rule.
-/
theorem watch_round (J : Round) (C : Cycle J.h) (δ : TranscriptBridge.Update m) :
    SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs programs)
        (TranscriptBridge.observed programs A J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs Device.programs)
        (TranscriptBridge.observed Device.programs A.target J.d δ) P J.n J.h J.graph C (J.d*m) J.i) :=
  CircuitContinuation.Watch.realRound A.target_matches δ P J C

/--
Compose the observed rounds, retaining the observer register across the
entire interaction.
-/
theorem watch (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (δ : TranscriptBridge.Update m) :
    SameChannel
      (TranscriptBridge.real (TranscriptBridge.programs programs) (TranscriptBridge.observed programs A d δ)
        P n h G C (d*m))
      (TranscriptBridge.real (TranscriptBridge.programs Device.programs)
        (TranscriptBridge.observed Device.programs A.target d δ) P n h G C (d*m)) :=
  SameChannel.sequence _ _ fun i => watch_round P A ⟨n,h,G,d,i⟩ C δ

end

end
end OwfCommit.FreshAncilla
