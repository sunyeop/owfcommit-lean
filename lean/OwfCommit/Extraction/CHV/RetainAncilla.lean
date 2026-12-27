import OwfCommit.Extraction.CHV.StrategyCoins
import OwfCommit.Quantum.InstrumentDilation
import OwfCommit.Quantum.KrausEquality

/-! Initialize a row workspace once, run a whole instrument there, and
discard it at the end. In particular two adaptive measurements can share
the same nonblank workspace. Every equality is on the unnormalized branch,
with an arbitrary untouched reference. -/
namespace OwfCommit.CHVRetainAncilla

open ClassicalInteraction OutputChannel RewindCircuit Matrix
open scoped Classical Kronecker
noncomputable section

variable {d e : ℕ} {Ω : Type} [Fintype Ω]
  (J : Rect d e) (isometry : Jᴴ * J = 1) (D : Channel e d) (I : Instrument Ω e)

private theorem sum_pair {a b : ℕ} {A : Type} [AddCommMonoid A] (F : Fin a → Fin b → A) :
    (∑ u : Fin (a*b), F (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) =
      ∑ i, ∑ j, F i j := by
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

def instrument : Instrument Ω d where
  rank o := I.rank o * D.rank
  kraus o u := let ij := finProdFinEquiv.symm u
    D.kraus ij.2 * I.kraus o ij.1 * J
  complete := by
    simp_rw [sum_pair (fun i j => (D.kraus j * I.kraus _ i * J)ᴴ * (D.kraus j * I.kraus _ i * J))]
    calc
      _ = Jᴴ * (∑ o, ∑ i, (I.kraus o i)ᴴ * (∑ j, (D.kraus j)ᴴ * D.kraus j) * I.kraus o i) * J := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp only [D.complete,Matrix.mul_one,I.complete,isometry]

def embedInput {r : ℕ} (ρ : JointOperator d r) : JointOperator e r :=
  let L := J ⊗ₖ (1 : Operator r)
  L * ρ * Lᴴ

def discardRef {r : ℕ} (ρ : JointOperator e r) : JointOperator d r :=
  ∑ j, let L := D.kraus j ⊗ₖ (1 : Operator r)
       L * ρ * Lᴴ

private theorem lift_mul {a b c r : ℕ} (A : Rect b c) (B : Rect a b) :
    (A * B) ⊗ₖ (1 : Operator r) = (A ⊗ₖ (1 : Operator r)) * (B ⊗ₖ (1 : Operator r)) := by
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem branch (o : Ω) {r : ℕ} (ρ : JointOperator d r) :
    (instrument J isometry D I).branch o ρ = discardRef D (I.branch o (embedInput J ρ)) := by
  unfold Instrument.branch
  change (∑ u : Fin (I.rank o * D.rank),
      let i := (finProdFinEquiv.symm u).1
      let j := (finProdFinEquiv.symm u).2
      let L := (D.kraus j * I.kraus o i * J) ⊗ₖ (1 : Operator r)
      L * ρ * Lᴴ) = _
  rw [sum_pair (fun i j => let L := (D.kraus j * I.kraus o i * J) ⊗ₖ (1 : Operator r)
    L * ρ * Lᴴ),Finset.sum_comm]
  simp only [discardRef,embedInput,Matrix.mul_sum,
    Matrix.sum_mul,lift_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rfl

/-- The two stages compose before the trace. The second stage acts on
the first stage's retained workspace, conditional on its reported label. -/
theorem adaptive {Ξ : Type} [Fintype Ξ] (Q : Ω → Instrument Ξ e) (z : Ξ) {r : ℕ}
    (ρ : JointOperator d r) :
    (instrument J isometry D (InstrumentComposition.thenBranch I Q)).branch z ρ =
      discardRef D (∑ o, (Q o).branch z (I.branch o (embedInput J ρ))) := by
  rw [branch,InstrumentComposition.thenBranch_branch]

open private OwfCommit.RewindCircuit.initialize_adjoint_mul from OwfCommit.Simulation.RewindCircuit

theorem blank_isometry (d : ℕ) {w : ℕ} (blank : Fin w) :
    (InstrumentDilation.zeroEmbedding d blank)ᴴ * InstrumentDilation.zeroEmbedding d blank = 1 :=
  OwfCommit.RewindCircuit.initialize_adjoint_mul d blank

def workspace {w : ℕ} (blank : Fin w) (I : Instrument Ω (d*w)) : Instrument Ω d :=
  instrument (InstrumentDilation.zeroEmbedding d blank) (blank_isometry d blank)
    (OutputChannel.discard d w) I

theorem workspace_branch {w r : ℕ} (blank : Fin w) (I : Instrument Ω (d*w)) (o : Ω) (ρ : JointOperator d r) :
    (workspace blank I).branch o ρ = discardRef (OutputChannel.discard d w)
      (I.branch o (embedInput (InstrumentDilation.zeroEmbedding d blank) ρ)) :=
  branch ..

end
end OwfCommit.CHVRetainAncilla
