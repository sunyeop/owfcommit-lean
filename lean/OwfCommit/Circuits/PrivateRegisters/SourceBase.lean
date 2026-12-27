import OwfCommit.Circuits.PrivateRegisters.BypassBase
import OwfCommit.Circuits.PrivateRegisters.RoundBase
import OwfCommit.Circuits.Transcript.Subject

/-!
# Statement preparation and return with untouched private memory

Moving a private index to the reference can be done independently for
each entry of the input. The initial public statement is identical on
the two sides. Its register is traced out on return.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction Matrix
open TranscriptCircuit (Subject)
open FrontierCircuit (Device)
open TranscriptBridge (Update attach sector sector_entry sector_attach sector_returned
  sourceReal lifted forget returned)
open CompiledViews (statementIndex)
open scoped Kronecker

open private OwfCommit.TranscriptBridge.proj OwfCommit.TranscriptBridge.read
  from OwfCommit.Transcripts.Simulation.Memory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 570000
set_option maxRecDepth 3000

variable {K : ReductionModel} {R : Relation}
  (D : WitnessPreservingReduction K R) (A : Subject) (P : BitProtocol)
  (n : ℕ) (X : TrueSample R) {m : ℕ}

theorem input :
    (lifted D A.system A.verifier n X).initial =
      attach (statementIndex X.statement) X.initial := by
  rw [attach,OwfCommit.TranscriptBridge.proj,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  change ((OutputChannel.discard X.privateDim (StatementRegister.width X.statement)).kraus
    (statementIndex X.statement))ᴴ ⊗ₖ (1 : Operator X.referenceDim) * X.initial *
    (((OutputChannel.discard X.privateDim (StatementRegister.width X.statement)).kraus
      (statementIndex X.statement))ᴴ ⊗ₖ (1 : Operator X.referenceDim))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  rfl

theorem source_target (δ : Update m) (a : Fin m) :
    sourceReal D A.system A.verifier P n X δ a =
      sourceReal D Device.programs A.target P n X δ a := by
  let Y := lifted D A.system A.verifier n X
  exact congrArg (returned (d := X.privateDim) (w := StatementRegister.width X.statement))
    (A.repeated P n Y.vertices Y.graph Y.witness Y.privateDim δ (attach a Y.initial))

variable {d w r : ℕ}

def Tagged (ρ : JointOperator ((d*w)*m) r) (σ : JointOperator ((1*w)*m) (d*r)) : Prop :=
  ∀ (i j : Fin d) (a b : Fin r) (t : Fin w),
    SameBlock (finProdFinEquiv (i,t),a) (finProdFinEquiv (j,t),b)
      (finProdFinEquiv (0,t),finProdFinEquiv (i,a))
      (finProdFinEquiv (0,t),finProdFinEquiv (j,b)) ρ σ

theorem tagged_input (B : Subject) (a : Fin m) :
    Tagged (d := X.privateDim) (w := StatementRegister.width X.statement)
      (attach a (lifted D A.system A.verifier n X).initial)
      (attach a (lifted D B.system B.verifier n (sample X)).initial) := by
  rw [input D A n X,input D B n (sample X)]
  intro i j u v t x y
  rw [sector_attach,sector_attach]
  split
  · change attach (statementIndex X.statement) X.initial
        (finProdFinEquiv (i,t),u) (finProdFinEquiv (j,t),v) =
      attach (statementIndex X.statement) (front X.initial)
        (finProdFinEquiv (0,t),finProdFinEquiv (i,u)) (finProdFinEquiv (0,t),finProdFinEquiv (j,v))
    rw [← sector_entry t t (attach (statementIndex X.statement) X.initial) i j u v,
      ← sector_entry t t (attach (statementIndex X.statement) (front X.initial)) 0 0
        (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)),sector_attach,sector_attach]
    split
    · exact (front_entry X.initial i j u v).symm
    · rfl
  · rfl

theorem Tagged.returned_back {ρ : JointOperator ((d*w)*m) r}
    {σ : JointOperator ((1*w)*m) (d*r)} (T : Tagged ρ σ) :
    returned (d := d) (w := w) ρ = back (d := d) (r := r) (returned (d := 1) (w := w) σ) := by
  ext ⟨u,a⟩ ⟨v,b⟩ : 1
  obtain ⟨⟨i,x⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin m ≃ _).surjective u
  obtain ⟨⟨j,y⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin m ≃ _).surjective v
  rw [back_entry,← sector_entry x y (returned (d := d) (w := w) ρ) i j a b,
    ← sector_entry x y (returned (d := 1) (w := w) σ) 0 0 (finProdFinEquiv (i,a))
      (finProdFinEquiv (j,b)),sector_returned,sector_returned]
  split
  · simp only [forget,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [sector_entry t t (sector x x ρ),sector_entry t t (sector x x σ)]
    exact T i j a b t x x
  · rfl

end
end OwfCommit.PrivateDimension
