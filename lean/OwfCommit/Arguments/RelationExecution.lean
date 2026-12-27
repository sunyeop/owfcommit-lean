import OwfCommit.Arguments.ArgumentReduction
import OwfCommit.Arguments.Soundness.GraphSoundness
import OwfCommit.Simulation.VerifierSimulation

/-!
# Soundness and simulation for the original relation

The soundness experiment samples a false statement jointly with prover memory, then runs
the graph protocol. The simulation experiment starts from a true pair and a joint
auxiliary state. Only the real execution uses the witness.
-/

namespace OwfCommit.RelationExecution

open ArgumentReduction HamiltonianProtocol ClassicalInteraction VerifierSimulation GraphSoundness
open scoped ENNReal ComplexOrder
noncomputable section

/-- A finite-dimensional prover state with unit trace. -/
structure Workspace where
  dim : ℕ
  density : Operator dim
  positive : density.PosSemidef
  normalized : density.trace = 1

/-- A statement with no witness and its correlated prover workspace. -/
structure FalseSample (R : Relation) where
  statement : Message
  falseInstance : ¬ HasWitness R statement
  prover : Workspace

/-- The same prover program determines the joint generator and the subsequent interaction. -/
structure FalseRuns (R : Relation) where
  Program : Type
  generate : Program → ℕ → PMF (FalseSample R)
  interact : Program → BitProtocol → ℕ → Message → GraphInstance → Workspace → PMF Bool

/-- Compute the graph from the sampled statement and pass the corresponding workspace to the
interaction. The result is the full distribution of the verifier's decision. -/
def FalseRuns.experiment {R K} (S : FalseRuns R) (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (A : S.Program) (n : ℕ) : PMF Bool :=
  (S.generate A n).bind fun sample =>
    S.interact A P n sample.statement (D.target n sample.statement) sample.prover

/-- Every generated statement reduces to a non-Hamiltonian graph, at every security
parameter. -/
theorem generatedGraph_false {R K} (D : WitnessPreservingReduction K R) (n : ℕ)
    (sample : FalseSample R) : ¬ Hamiltonian (D.target n sample.statement).graph :=
  D.false_target n sample.falseInstance

/-- The uniform graph program runs the original generator and prover and
    computes the public reduction. The equation identifies its whole Boolean law. -/
structure FalseCompilation {R K E P} (D : WitnessPreservingReduction K R)
    (S : FalseRuns R) (G : SoundnessRealization E P) where
  program : S.Program → G.Repeated
  law : ∀ A n, S.experiment D P A n = G.repeatedExperiment (program A) n

/-- Equality of the acceptance laws transfers the graph soundness bound to each source
prover under collapse-binding. -/
theorem FalseCompilation.sound {R K E P D S G} (L : FalseCompilation
    (R := R) (K := K) (E := E) (P := P) D S G) (binding : CollapseBinding E P)
    (A : S.Program) : Negligible (fun n => S.experiment D P A n true) := by
  exact (G.sound binding (L.program A)).congr fun n =>
    (congrArg (fun p : PMF Bool => p true) (L.law A n)).symm

/-- A valid pair and an arbitrary joint state of the verifier's private register and an
untouched reference. -/
structure TrueSample (R : Relation) where
  statement : Message
  witness : Message
  valid : R statement witness
  privateDim : ℕ
  referenceDim : ℕ
  initial : JointOperator privateDim referenceDim
  positive : initial.PosSemidef
  normalized : initial.trace = 1

/-- Only the real protocol receives the witness. Both programs act on the private register,
and the semantics extends each action by the identity on the reference. -/
structure RelationViewModel where
  Verifier : Type
  Simulator : Type
  real : Verifier → BitProtocol → ℕ → Message → Message → (d : ℕ) → Instrument Unit d
  simulated : Simulator → BitProtocol → ℕ → Message → (d : ℕ) → Instrument Unit d

/-- Apply the real and simulated channels to the same joint state and retain the private
register together with the reference. -/
def RelationViewModel.views {R} (W : RelationViewModel) (P : BitProtocol)
    (A : W.Verifier) (S : W.Simulator) (n : ℕ) (X : TrueSample R) : ReceiverViews := by
  let applyChannel (b : Bool) : Instrument Unit X.privateDim :=
    if b then W.simulated S P n X.statement X.privateDim
    else W.real A P n X.statement X.witness X.privateDim
  exact {
    dim := X.privateDim * X.referenceDim
    state := fun b => jointToOperator ((applyChannel b).branch () X.initial)
    positive := fun b => jointToOperator_pos ((applyChannel b).branch_pos () X.positive)
    normalized := fun b => by
      rw [trace_jointToOperator]
      simpa [X.normalized] using (applyChannel b).sum_branch_trace X.initial }

/-- Choose one simulator for each verifier before choosing a statement-length bound. For
each polynomial bound, one negligible function controls the distance for all true pairs
within the bound and all initial joint states. -/
def RelationViewModel.StatisticalSimulation (W : RelationViewModel) (P : BitProtocol)
    (R : Relation) : Prop :=
  ∀ A : W.Verifier, ∃ S : W.Simulator, ∀ C k : ℕ, ∃ ε : ℕ → ℝ≥0∞,
    Negligible ε ∧ ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      (W.views P A S n X).traceDistance ≤ ε n

/-- Every effect on the source view is represented by one effect on the graph view with the
same acceptance probability in both experiments. -/
def TestsThrough (outer inner : ReceiverViews) : Prop :=
  ∀ T : Operator outer.dim, T.PosSemidef → (1-T).PosSemidef →
    ∃ U : Operator inner.dim, U.PosSemidef ∧ (1-U).PosSemidef ∧
      ∀ b, (T * outer.state b).trace.re = (U * inner.state b).trace.re

/-- Pulling back all final tests bounds the source trace distance by the graph trace
distance. -/
theorem TestsThrough.distance_le {outer inner} (h : TestsThrough outer inner) :
    outer.traceDistance ≤ inner.traceDistance := by
  apply outer.traceDistance_le_of_all_effects
  intro T ht hc
  obtain ⟨U, hu, huc, heq⟩ := h T ht hc
  rw [outer.effectGap_eq_acceptanceDifference, heq false, heq true,
    ← inner.effectGap_eq_acceptanceDifference]
  exact inner.effectGap_abs_le_traceDistance U hu huc

/-- A verifier for the original statement is run by a single graph
    verifier; its original input may be kept in its auxiliary register.
    Translation back to a source simulator is uniform in the statement. -/
structure VerifierCompilation {R K} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (W : RelationViewModel) (V : ViewModel) where
  toGraph : W.Verifier → V.Verifier
  fromGraph : W.Verifier → V.Simulator → W.Simulator
  liftInput : (A : W.Verifier) → (n : ℕ) → (X : TrueSample R) → TrueInput
  publicGraph : ∀ A n X,
    (⟨(liftInput A n X).vertices, (liftInput A n X).graph⟩ : GraphInstance) =
      D.target n X.statement
  interpret : ∀ A S n X,
    TestsThrough (W.views P A (fromGraph A S) n X) (V.views P (toGraph A) S n (liftInput A n X))

/-- Transfer statistical simulation to the original relation using the common readout and
the polynomial bound on the reduced graph size. -/
theorem VerifierCompilation.secure {R K D P W V} (L : VerifierCompilation (R := R) (K := K) D P W V)
    (hs : V.StatisticalSimulation P) : W.StatisticalSimulation P R := by
  intro A
  obtain ⟨S,hS⟩ := hs (L.toGraph A)
  refine ⟨L.fromGraph A S, ?_⟩
  intro C k
  obtain ⟨A',j,hsize⟩ := D.target_polynomial_on_bound C k
  obtain ⟨ε,hε,h⟩ := hS A' j
  refine ⟨ε,hε,fun n X hn => (L.interpret A S n X).distance_le.trans (h n _ ?_)⟩
  exact (congrArg GraphInstance.vertices (L.publicGraph A n X)).le.trans (hsize n X.statement hn)

end
end OwfCommit.RelationExecution
