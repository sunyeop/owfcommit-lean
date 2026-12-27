import OwfCommit.Circuits.Transcript.Subject
import OwfCommit.Circuits.Transcript.LiftingBase
import OwfCommit.Circuits.Transcript.Graph

/-!
# Returning the source private register and a separate classical record

Both arms receive the same statement and initial label. Applying the
same private channels on both sides removes the padding, reads the
record in the computational basis and traces out the public statement.
These operations preserve the auxiliary reference and cannot increase
the distinguishing distance.
-/

namespace OwfCommit.TranscriptCircuit

open ArgumentReduction ClassicalInteraction RelationExecution OutputChannel Matrix
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm)
open CircuitSimulatorTrace (embed Realizes)
open TranscriptBridge (attach lifted returned keep keep_apply)
open CompiledViews (withReference)
open StatementRegister (width)
open scoped Kronecker ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2900

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

/-- Physical simulation on an arbitrary joint input. The reference
dimension only indexes the identity extension of the private maps. -/
def execute (B : Algorithm) (n : ℕ) (x : Message) (d r : ℕ) (ρ : JointOperator d r)
    {M : ℕ} (a : Fin M)
    (fit : 2^Nat.clog 2 ((d * width x)*M) = (d * width x)*M) :
    Operator ((d*M)*r) :=
  let g := D.target n x
  let J := CompiledViews.embed x d ⊗ₖ (1 : Operator r)
  let I := FrontierCircuit.Simulation.graph B n g.vertices g.graph ((d * width x)*M)
  let σ := I.branch () (embed (attach a (J * ρ * Jᴴ)))
  (withReference (keep d (width x) M) r).apply
    ((withReference (unpad fit) r).apply (jointToOperator σ))

theorem execute_realizes (B : Algorithm) (n : ℕ) (x : Message) (d r : ℕ)
    (ρ : JointOperator d r) {M : ℕ} (a : Fin M)
    (fit : 2^Nat.clog 2 ((d * width x)*M) = (d * width x)*M)
    (I : Instrument Unit ((d * width x)*M))
    (exact : Realizes (FrontierCircuit.Simulation.graph B n (D.target n x).vertices
      (D.target n x).graph ((d * width x)*M)) I) :
    execute D B n x d r ρ a fit =
      let J := CompiledViews.embed x d ⊗ₖ (1 : Operator r)
      jointToOperator (returned (d := d) (w := width x)
        (I.branch () (attach a (J * ρ * Jᴴ)))) := by
  dsimp only [execute]
  rw [exact _,unpad_embed,keep_apply]

variable (A : Subject) (E : Device) (P : BitProtocol) (B : Algorithm) (n : ℕ)
  (X : TrueSample R) {M : ℕ} (a : Fin M)
  (fit : 2^Nat.clog 2 ((X.privateDim * width X.statement)*M) =
    (X.privateDim * width X.statement)*M)

def returnedViews : ReceiverViews :=
  let Y := widened (lifted D A.system A.verifier n X) a
  let v := graphViews P E B n Y
  Channel.mapViews (Channel.mapViews v (withReference (unpad fit) X.referenceDim))
    (withReference (keep X.privateDim (width X.statement) M) X.referenceDim)

theorem returned_distance_le :
    (returnedViews D A E P B n X a fit).traceDistance ≤
      (graphViews P E B n (widened (lifted D A.system A.verifier n X) a)).traceDistance :=
  (Channel.traceDistance_mapViews_le _ _).trans (Channel.traceDistance_mapViews_le _ _)

theorem returned_real :
    (returnedViews D A E P B n X a fit).state false =
      let Y := lifted D A.system A.verifier n X
      jointToOperator (returned (d := X.privateDim) (w := width X.statement)
        ((graphReal P E n (widened Y a)).branch () (attach a Y.initial))) := by
  let Y := lifted D A.system A.verifier n X
  let σ := (graphReal P E n (widened Y a)).branch () (attach a Y.initial)
  change (withReference (keep X.privateDim (width X.statement) M) X.referenceDim).apply
    ((withReference (unpad fit) X.referenceDim).apply (jointToOperator (embed σ))) = _
  rw [unpad_embed,keep_apply]

theorem returned_simulated :
    (returnedViews D A E P B n X a fit).state true =
      execute D B n X.statement X.privateDim X.referenceDim X.initial a fit := rfl

/-- The graph guarantee is uniform in the initial transcript and register
dimensions. The statement bound controls the number of graph vertices
through the same public reduction as in the source argument. -/
theorem GraphBound.returned {P : BitProtocol} {alg : Device → Algorithm}
    (h : GraphBound P alg) (E : Device) (c k : ℕ) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ (A : Subject) n (X : TrueSample R),
      X.statement.length ≤ c*(n+1)^k → ∀ {M : ℕ} (a : Fin M)
        (fit : 2^Nat.clog 2 ((X.privateDim * width X.statement)*M) =
          (X.privateDim * width X.statement)*M),
        (returnedViews D A E P (alg E) n X a fit).traceDistance ≤ ε n := by
  obtain ⟨C,l,cap⟩ := D.target_polynomial_on_bound c k
  obtain ⟨ε,small,bound⟩ := h E C l
  refine ⟨ε,small,fun A n X hx M a fit => ?_⟩
  exact (returned_distance_le D A E P (alg E) n X a fit).trans
    (bound n _ (cap n X.statement hx))

end
end OwfCommit.TranscriptCircuit
