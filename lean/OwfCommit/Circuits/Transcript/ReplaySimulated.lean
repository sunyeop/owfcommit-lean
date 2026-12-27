import OwfCommit.Circuits.Transcript.Replay
import OwfCommit.Circuits.Transcript.ReplayFailure
import OwfCommit.Circuits.Transcript.Lifting

/-!
# Reading the physical simulator's output

The simulated bank need not have exactly the real support. The probability
that any occupied slot fails to read or any of the certified bounds fails
is at most the distinguishing distance of the unprocessed returned views.
The same bound works simultaneously for all reference systems.
-/
namespace OwfCommit.TranscriptCircuit
open ArgumentReduction ClassicalInteraction RelationExecution Matrix
open SequentialSoundness
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm isometry isometry_apply)
open TranscriptBridge (attach lifted returned)
open TranscriptBuffer (Processor)
open StatementRegister (width)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 660000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {n M B : ℕ} (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor)
  (A : Subject) (T : Device) (P : BitProtocol) (alg : Algorithm) (X : TrueSample R)
  (fit : 2^Nat.clog 2 ((X.privateDim * width X.statement)*M) =
    (X.privateDim * width X.statement)*M)

/-- Sum of the probabilities of every bank label failing the readout
specification. This expression uses the actual simulated output. -/
def readoutFailure : ℝ :=
  let τ := execute D alg n X.statement X.privateDim X.referenceDim X.initial s.blank fit
  s.failure H (d := X.privateDim) (r := X.referenceDim)
    (τ.submatrix finProdFinEquiv finProdFinEquiv)

theorem readoutFailure_le
    (proof : let Y := lifted D A.system A.verifier n X
      Replay.Recorded A s H Y P
        ((graphReal P T n (widened Y s.blank)).branch () (attach s.blank Y.initial))) :
    ENNReal.ofReal (readoutFailure D s H alg X fit) ≤
      (returnedViews D A T P alg n X s.blank fit).traceDistance := by
  let Y := lifted D A.system A.verifier n X
  let v := returnedViews D A T P alg n X s.blank fit
  let σ := (graphReal P T n (widened Y s.blank)).branch () (attach s.blank Y.initial)
  let ρ := returned (d := X.privateDim) (w := width X.statement) σ
  let τ := execute D alg n X.statement X.privateDim X.referenceDim X.initial s.blank fit
  let I := isometry (1 : Operator ((X.privateDim*M)*X.referenceDim)) (by simp)
  have id (Z : Operator ((X.privateDim*M)*X.referenceDim)) : I.apply Z = Z := by
    rw [isometry_apply]
    simp
  have h : I.apply (v.state false) = jointToOperator ρ :=
    (id _).trans (returned_real D A T P alg n X s.blank fit)
  have k : I.apply (v.state true) =
      jointToOperator (d := X.privateDim*M) (r := X.referenceDim)
        (τ.submatrix finProdFinEquiv finProdFinEquiv) := by
    refine (id _).trans ?_
    change τ = _
    ext i j : 1
    simp only [jointToOperator,submatrix_apply,Equiv.apply_symm_apply]
  exact s.failure_le H v I ρ _ h k (Replay.returned_readout s H
    (d := X.privateDim) (w := width X.statement) (σ := σ) proof.valid)

/-- Any established graph simulation bound transfers with the same
negligible function. No postselection of successful reads is used. -/
theorem GraphBound.readout {P : BitProtocol} {F : Device → Algorithm}
    (h : GraphBound P F) (T : Device) (c k : ℕ) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ (A : Subject) n (X : TrueSample R),
      X.statement.length ≤ c*(n+1)^k → ∀ {M B : ℕ}
        (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor)
        (fit : 2^Nat.clog 2 ((X.privateDim * width X.statement)*M) =
          (X.privateDim * width X.statement)*M),
        let Y := lifted D A.system A.verifier n X
        Replay.Recorded A s H Y P
          ((graphReal P T n (widened Y s.blank)).branch () (attach s.blank Y.initial)) →
        ENNReal.ofReal (readoutFailure D s H (F T) X fit) ≤ ε n := by
  obtain ⟨ε,small,bound⟩ := GraphBound.returned D h T c k
  refine ⟨ε,small,?_⟩
  intro A n X hx M B s H fit Y proof
  exact (readoutFailure_le D s H A T P (F T) X fit proof).trans (bound A n X hx s.blank fit)

end
end OwfCommit.TranscriptCircuit
