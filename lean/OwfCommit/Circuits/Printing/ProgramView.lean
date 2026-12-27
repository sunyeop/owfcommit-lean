import OwfCommit.Circuits.Printing.Match
import OwfCommit.Circuits.Printing.View

/-!
# The full interaction, retained reference and separate record

The real finite-control run uses the guarded clocked program. The same
circuit verifier preserves all online record updates, and therefore
every statistic of the complete record. The two implementations need
not number histories alike or use the same size of transcript register.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open HamiltonianProtocol GuessCircuitCost VerifiedSimulation
open CircuitModel (SameChannel)
open SharedOpeningProgram (Hardware)
open TranscriptBridge (Event logFor fullViews fullReal Update real sourceReal lifted)
open TranscriptBuffer (relabel)
open UniformDirectedCompiler (Compiler)
open CompiledViews (withReference)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 3300

variable {V : Verifier} {M : Hardware} (H : V.Implements M)
  {R : Relation} (D : Compiler R) (P : BitProtocol)

local notation "D₀" => D.toBinary.toReduction
local notation "A" => CircuitContinuation.programs
local notation "B" => CircuitAlphabet.programs

include H in
theorem Implements.rounds (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ)
    {m : ℕ} (δ : Update m) :
    SameChannel
      (real (TranscriptBridge.programs A) (TranscriptBridge.observed A V.port d δ) P n h G C (d*m))
      (real (TranscriptBridge.programs B) (TranscriptBridge.observed B (guarded M V.coefficient V.degree).denote d δ) P n h G C (d*m)) :=
  SameChannel.sequence _ _ fun i =>
    CircuitContinuation.Watch.realRound H.matching δ P ⟨n,h,G,d,i⟩ C

include H in
theorem Implements.monitor (n : ℕ) (X : TrueSample R) {k : ℕ} (δ : Update k) (a : Fin k) :
    sourceReal D₀ A V.port P n X δ a = sourceReal D₀ B (guarded M V.coefficient V.degree).denote P n X δ a := by
  have e (Y : VerifierSimulation.TrueInput) :
      TranscriptBridge.output A V.port P n Y δ a =
        TranscriptBridge.output B (guarded M V.coefficient V.degree).denote P n Y δ a :=
    H.rounds P n Y.vertices Y.graph Y.witness Y.privateDim δ
      (TranscriptBridge.attach a Y.initial)
  unfold sourceReal
  rw [e (lifted D₀ A V.port n X)]
  rfl

def programActual (N : Hardware) (c k n : ℕ) (X : TrueSample R) {m : ℕ}
    (g : List Event → Fin m) :=
  let W := (guarded N c k).denote
  let f := (logFor B W P n D₀ X).decode
  let v := fullViews B W P n D₀ X
  (withReference (relabel X.privateDim (g ∘ f)) X.referenceDim).apply (v.state false)

include H in
theorem Implements.actual_eq (n : ℕ) (X : TrueSample R) {m : ℕ} (g : List Event → Fin m) :
    actual D V P n X g = programActual D P M V.coefficient V.degree n X g := by
  dsimp only [actual,programActual]
  rw [TranscriptBridge.full_real]
  let T := logFor A V.port P n D₀ X
  refine TranscriptCircuit.Replay.labels D₀ B (guarded M V.coefficient V.degree).denote P n X _ T.decode
    (fullReal A V.port P n D₀ X) ?_ g
  intro k δ a
  rw [← H.monitor D P]
  exact TranscriptBridge.replay A V.port P n D₀ X k δ a

end
end OwfCommit.PrintedCircuit.Static.Verifier
