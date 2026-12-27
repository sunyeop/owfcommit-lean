import OwfCommit.Quantum.InstrumentComposition
import OwfCommit.Quantum.KrausEquality

/-! Finite adaptive executions with one Kraus operator for each fine measurement
outcome. Outcomes that produce the same public report still have distinct paths. -/
namespace OwfCommit.AdaptivePath

open ClassicalInteraction Matrix
open scoped Classical Kronecker
noncomputable section
set_option quotPrecheck false

/-- A leaf returns a classical label. At a step each measurement outcome selects its own
continuation and Kraus operator. -/
inductive Tree (Ω : Type) (d : ℕ) where
  | leaf (out : Ω)
  | step {m : ℕ} (K : Fin m → Operator d) (next : Fin m → Tree Ω d)

namespace Tree
variable {Ω Ξ : Type} {d r : ℕ}

/-- Sum the joint outputs of all paths ending with the chosen label. Each path acts only on
the private register. -/
def apply : Tree Ω d → Ω → JointOperator d r → JointOperator d r
  | .leaf out, z, ρ => if out = z then ρ else 0
  | .step K next, z, ρ => ∑ i, (next i).apply z (extendReference d r (K i) * ρ * (extendReference d r (K i))ᴴ)

/-- Continue from each leaf using its classical label. -/
def bind (T : Tree Ω d) (f : Ω → Tree Ξ d) : Tree Ξ d :=
  match T with
  | .leaf out => f out
  | .step K next => .step K fun i => (next i).bind f

@[simp] theorem apply_zero (T : Tree Ω d) (z : Ω) : T.apply z (0 : JointOperator d r) = 0 := by
  induction T with
  | leaf => simp [apply]
  | step K next ih => simp [apply,ih]

theorem apply_sum {ι : Type} (T : Tree Ω d) (z : Ω) (s : Finset ι) (ρ : ι → JointOperator d r) :
    T.apply z (∑ i ∈ s, ρ i) = ∑ i ∈ s, T.apply z (ρ i) := by
  induction T generalizing ρ with
  | leaf out => by_cases eq : out = z <;> simp [apply,eq]
  | step K next ih =>
    simp only [apply,Matrix.mul_sum,Matrix.sum_mul,ih]
    rw [Finset.sum_comm]

/-- Sequential composition sums over intermediate labels with the original branch weights. -/
theorem bind_apply [Fintype Ω] (T : Tree Ω d) (f : Ω → Tree Ξ d) (z : Ξ) (ρ : JointOperator d r) :
    (T.bind f).apply z ρ = ∑ o, (f o).apply z (T.apply o ρ) := by
  induction T generalizing ρ with
  | leaf out =>
    simp only [bind,apply]
    symm
    rw [Finset.sum_eq_single out]
    · simp
    · intro b _ ne
      simp [Ne.symm ne]
    · simp
  | step K next ih =>
    simp only [bind,apply,ih,apply_sum]
    rw [Finset.sum_comm]

end Tree
end
end OwfCommit.AdaptivePath
