import OwfCommit.Quantum.OutputChannel

/-!
# Encoding relation inputs for a graph verifier

Translate a true statement and its witness to a graph and a cycle, and embed the private
input isometrically while preserving the reference. The compilation requires a common output
channel for the real and simulated graph views.
-/
namespace OwfCommit.RelationEncoding

open ArgumentReduction ClassicalInteraction HamiltonianProtocol RelationExecution VerifierSimulation Matrix
open scoped ComplexOrder Kronecker
noncomputable section

/-- The graph verifier can retain the original public statement in its private
    memory. Its initialization acts on the private register alone. -/
structure Encoding (Verifier : Type) where
  width : Verifier → ℕ → Message → ℕ → ℕ
  embed : (A : Verifier) → (n : ℕ) → (x : Message) → (d : ℕ) →
    Matrix (Fin (width A n x d)) (Fin d) ℂ
  isometry : ∀ A n x d, (embed A n x d)ᴴ * embed A n x d = 1

private def prepare {d e r : ℕ} (J : Matrix (Fin e) (Fin d) ℂ) (ρ : JointOperator d r) :
    JointOperator e r := (J ⊗ₖ (1 : Operator r)) * ρ * (J ⊗ₖ (1 : Operator r))ᴴ

private theorem prepare_trace {d e r : ℕ} (J : Matrix (Fin e) (Fin d) ℂ) (hJ : Jᴴ * J = 1)
    (ρ : JointOperator d r) : (prepare J ρ).trace = ρ.trace := by
  unfold prepare
  rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hJ, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

def ordering {K R} (D : WitnessPreservingReduction K R) (n : ℕ) (X : TrueSample R) :
    Relabeling (D.target n X.statement).vertices := (D.translate_valid n X.valid).choose

theorem translate_ordering {K R} (D : WitnessPreservingReduction K R) (n : ℕ) (X : TrueSample R) :
    D.translate n X.statement X.witness = some (ordering D n X) := (D.translate_valid n X.valid).choose_spec.1

def graphInput {K R Verifier} (D : WitnessPreservingReduction K R) (J : Encoding Verifier)
    (A : Verifier) (n : ℕ) (X : TrueSample R) : TrueInput where
  vertices := (D.target n X.statement).vertices
  graph := (D.target n X.statement).graph
  witness := orderedCycle (ordering D n X)
  validCycle := (D.translate_valid n X.valid).choose_spec.2.1
  containsCycle := (D.translate_valid n X.valid).choose_spec.2.2
  privateDim := J.width A n X.statement X.privateDim
  referenceDim := X.referenceDim
  initial := prepare (J.embed A n X.statement X.privateDim) X.initial
  initial_pos := X.positive.mul_mul_conjTranspose_same _
  initial_trace := (prepare_trace _ (J.isometry _ _ _ _) _).trans X.normalized

/-- One compiler across input lengths and one output channel common to its
    real and simulated evaluations. The two equations are state-level
    specifications of the implementation on the translated input. -/
structure Compilation {R K} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (W : RelationViewModel) (V : ViewModel) where
  toGraph : W.Verifier → V.Verifier
  fromGraph : W.Verifier → V.Simulator → W.Simulator
  input : Encoding W.Verifier
  readout : (A : W.Verifier) → V.Simulator → (n : ℕ) → (x : Message) → (d r : ℕ) →
    OutputChannel.Channel (input.width A n x d * r) (d * r)
  output : ∀ A S n X b, (W.views P A (fromGraph A S) n X).state b =
    (readout A S n X.statement X.privateDim X.referenceDim).apply
      ((V.views P (toGraph A) S n (graphInput D input A n X)).state b)

def Compilation.toVerifierCompilation {R K D P W V} (L : Compilation (R := R) (K := K) D P W V) :
    VerifierCompilation D P W V :=
  OutputChannel.verifierCompilation D P W V L.toGraph L.fromGraph (graphInput D L.input)
    (fun _ _ _ => rfl) (fun A S n X => L.readout A S n X.statement X.privateDim X.referenceDim) L.output

end
end OwfCommit.RelationEncoding
