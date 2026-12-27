import OwfCommit.Circuits.AdaptiveControl.AdaptivePath
import OwfCommit.Simulation.MatchedColumnSimulator

/-! The private operator of a transcript is the product of its actual fine
outcome operators in chronological order. Keeping a distinct workspace label
for each such path retains interference within a path. -/
namespace OwfCommit.AdaptivePath.Tree
open ClassicalInteraction Matrix KrausEquality RewindCircuit
open scoped Classical Kronecker
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality
variable {Ω : Type} {d r : ℕ}

def Path : Tree Ω d → Type
  | .leaf _ => Unit
  | @step _ _ m _ next => (i : Fin m) × Path (next i)

instance pathFintype : (T : Tree Ω d) → Fintype T.Path
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | @step _ _ m _ next => by
    letI (i : Fin m) : Fintype (Path (next i)) := pathFintype (next i)
    exact inferInstanceAs (Fintype ((i : Fin m) × Path (next i)))

def outcome : (T : Tree Ω d) → T.Path → Ω
  | .leaf out, _ => out
  | .step _ next, ⟨i,p⟩ => (next i).outcome p

def product : (T : Tree Ω d) → T.Path → Operator d
  | .leaf _, _ => 1
  | .step K next, ⟨i,p⟩ => (next i).product p * K i

def selected (T : Tree Ω d) (z : Ω) (p : T.Path) : Operator d :=
  if T.outcome p = z then T.product p else 0

private theorem extend_product (A B : Operator d) :
    extendReference d r (A * B) = extendReference d r A * extendReference d r B := by
  change (A * B) ⊗ₖ (1 : Operator r) = (A ⊗ₖ (1 : Operator r)) * (B ⊗ₖ (1 : Operator r))
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

/-- The sum includes every fine label, even when different labels yielded
the same classical transcript. It is valid for all joint input operators. -/
theorem apply_paths (T : Tree Ω d) (z : Ω) (ρ : JointOperator d r) :
    T.apply z ρ = ∑ p : T.Path, if T.outcome p = z then
      let K := extendReference d r (T.product p)
      K * ρ * Kᴴ else 0 := by
  induction T generalizing ρ with
  | leaf out =>
    change (if out = z then _ else _) = ∑ _ : Unit, if out = z then _ else _
    rw [Fintype.sum_unique]
    have one : extendReference d r (1 : Operator d) = 1 := Matrix.one_kronecker_one
    simp only [product,one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  | @step m K next ih =>
    change (∑ i, _) = ∑ p : (i : Fin m) × (next i).Path, _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    apply Finset.sum_congr rfl
    intro p _
    change (if (next i).outcome p = z then _ else 0) =
      (if (next i).outcome p = z then _ else 0)
    split
    · simp only [product,extend_product,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    · rfl

theorem apply_selected (T : Tree Ω d) (z : Ω) (ρ : JointOperator d r) :
    T.apply z ρ = referenceAction (T.selected z) ρ := by
  rw [apply_paths]
  change (∑ p, _) = ∑ p, _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hit : T.outcome p = z
  · simp only [hit,selected,ite_true]; rfl
  · simp [selected,hit]

/-- An exact description on a trivial reference already fixes the private
branch on all inputs. -/
theorem private_eq [Fintype Ω] {T : Tree Ω d} {I : Instrument Ω d} (z : Ω)
    (same : ∀ ρ : JointOperator d 1, I.branch z ρ = T.apply z ρ) (σ : Operator d) :
    privateAction (I.kraus z) σ = privateAction (T.selected z) σ := by
  have tensor (α : Type) [Fintype α] (K : α → Operator d) :
      referenceAction K (σ ⊗ₖ (1 : Operator 1)) = privateAction K σ ⊗ₖ (1 : Operator 1) :=
    OwfCommit.KrausEquality.action_tensor K σ 1
  have eq := same (σ ⊗ₖ (1 : Operator 1))
  rw [T.apply_selected] at eq
  change referenceAction (I.kraus z) _ = _ at eq
  rw [tensor,tensor] at eq
  ext i j : 1
  have val := congrArg (fun M : JointOperator d 1 => M (i,0) (j,0)) eq
  simpa [Matrix.kronecker_apply] using val

end
end OwfCommit.AdaptivePath.Tree
