import OwfCommit.Circuits.Printing.ProgramView

/-!
# One simulator for a circuit verifier and its guarded implementations

For each verifier input and transcript statistic, the real state is the same
for the circuit and every matching finite program run with the circuit's
request guard.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ArgumentReduction RelationExecution
open PrivateDimension (Pair)
open TranscriptCircuit (SlotsDecoder)
open TranscriptBuffer (Processor)
open TranscriptBridge (Event)
open UniformDirectedCompiler (Compiler)
open SharedOpeningProgram (Hardware)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {R : Relation} (D : Compiler R) {H : Processor} (L : SlotsDecoder H)
  (V : Verifier) (P : BitProtocol) (M : Machine)

/--
The same pair of real and simulated states witnesses the trace-distance
bound for all finite programs implementing the guarded verifier.
-/
def Common : Prop :=
  ∀ c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      ∃ z : Observation X.privateDim X.referenceDim,
        M.simulate L (request n X) X.initial = some z ∧
        ∀ {m} (g : List Event → Fin m),
          ∃ v : Pair ((X.privateDim*m)*X.referenceDim),
            v.state false = actual D V P n X g ∧
            v.state true = statistic z g ∧ v.views.traceDistance ≤ ε n ∧
            ∀ N : Hardware, V.Implements N →
              v.state false = programActual D P N V.coefficient V.degree n X g

/--
Exact agreement with every matching guarded program adds no simulation
error to the circuit comparison.
-/
theorem common_iff : V.Common D L P M ↔ Close D L V P M := by
  constructor
  · intro h c k
    obtain ⟨ε,a,b⟩ := h c k
    refine ⟨ε,a,fun n X e => ?_⟩
    obtain ⟨z,u,d⟩ := b n X e
    refine ⟨z,u,fun {_} g => ?_⟩
    obtain ⟨v,f,j,p,_⟩ := d g
    exact ⟨v,f,j,p⟩
  · intro h c k
    obtain ⟨ε,a,b⟩ := h c k
    refine ⟨ε,a,fun n X e => ?_⟩
    obtain ⟨z,u,d⟩ := b n X e
    refine ⟨z,u,fun {_} g => ?_⟩
    obtain ⟨v,f,j,p⟩ := d g
    exact ⟨v,f,j,p,fun _ h => f.trans (h.actual_eq D P n X g)⟩

end
end OwfCommit.PrintedCircuit.Static.Verifier
