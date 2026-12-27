import OwfCommit.Circuits.Printing.SessionView
import OwfCommit.Circuits.Printing.RoundLaw

/-!
# One simulator for a circuit verifier and matching finite verifiers

The finite verifier uses its input-sized semantics throughout the
interaction. The circuit checks its request guard internally. Matching
sessions preserve the full joint view, including the public record.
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
The comparison pair for each input and log statistic also witnesses
security for every finite verifier with the same observed rounds of `P`.
-/
def Shared : Prop :=
  ∀ c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      ∃ z : Observation X.privateDim X.referenceDim,
        M.simulate L (request n X) X.initial = some z ∧
        ∀ {m} (g : List Event → Fin m),
          ∃ v : Pair ((X.privateDim*m)*X.referenceDim),
            v.state false = actual D V P n X g ∧
            v.state true = statistic z g ∧ v.views.traceDistance ≤ ε n ∧
            ∀ N : Hardware, V.Sessions P N →
              v.state false = nativeActual D P N n X g

/--
The circuit comparison implies and follows from the common comparison with
all matching unguarded executions.
-/
theorem shared_iff : V.Shared D L P M ↔ Close D L V P M := by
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
    exact ⟨v,f,j,p,fun _ h => f.trans (h.actual_eq D n X g)⟩

open InputSizedVerifier (native)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

/--
Every circuit verifier has a matching finite program. Conversely, every
finite verifier has a framed circuit agreeing on observed rounds of `P`.
The two models therefore admit the same round transformations.
-/
structure Agreement (P : BitProtocol) : Prop where
  from_circuit : ∀ V : Verifier, ∃ N : Hardware,
    CircuitContinuation.Matches V.port (CircuitModel.machine N) ∧ V.Sessions P N
  from_finite : ∀ N : Hardware, ∃ V : Verifier,
    V.form = .framed ∧ V.Implements N ∧ V.Sessions P N
  laws : ∀ T : RoundLaw, (∃ N : Hardware, law P native N = T) ↔
    ∃ V : Verifier, law P CircuitContinuation.programs V.port = T

/--
For the constructed protocol, choose request guards large enough for the
session comparisons before choosing any particular execution.
-/
theorem agreement {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    Agreement (protocol hf) := by
  refine ⟨?_,reachable hf,session_iff hf⟩
  intro V
  obtain ⟨N,h,e⟩ := V.unguarded
  exact ⟨N,h,e _⟩

end
end OwfCommit.PrintedCircuit.Static.Verifier
