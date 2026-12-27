import OwfCommit.Circuits.Printing.Station
import OwfCommit.Arguments.Provers.CodecBounds

/-!
# Reachable graph requests at a fixed protocol and reduction

The assumptions on a request concern only generated samples, the
actual repetition range and bounded transcripts and control. The
quantum state is deliberately unrestricted at the given private width.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Station

open ArgumentReduction RelationExecution HamiltonianProtocol
open SharedOpeningProgram (Query)
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 2900

def Narrow (P : BitProtocol) (n u : ℕ) (t : Transcript) : Prop :=
  t.length ≤ P.rounds n ∧ NPCodecBounds.Fits u t

structure RequestBound {R : Relation} {K : ReductionModel} (A : Station R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol) (U L : ℕ → ℕ) : Prop where
  start : ∀ n (z : FalseSample R), z ∈ (A.strategy.generate n).support →
    let G := D.target n z.statement
    (Query.start n ⟨z.statement,G,0,fun _ => [],[],0⟩).encode.length < L n
  send : ∀ n (z : FalseSample R), z ∈ (A.strategy.generate n).support →
    let G := D.target n z.statement
    ∀ (j : ℕ) (e : Edge G.vertices) (earlier : Commitments G.vertices)
        (t : Transcript) (c : Message),
      j < logSquaredRounds n → (∀ a, Narrow P n (U n) (earlier a)) →
      Narrow P n (U n) t → c.length ≤ U n →
      (Query.send n ⟨z.statement,G,j,earlier,c,2^A.first.data n⟩ e t).encode.length < L n
  answer : ∀ n (z : FalseSample R), z ∈ (A.strategy.generate n).support →
    let G := D.target n z.statement
    ∀ (j : ℕ) (t : Commitments G.vertices) (b : Bool) (c : Message),
      j < logSquaredRounds n → (∀ e, Narrow P n (U n) (t e)) → c.length ≤ U n →
      (Query.answer n ⟨z.statement,G,j,t,c,2^A.first.data n⟩ b).encode.length < L n

end
end OwfCommit.PrintedCircuit.Static.Window.Station
