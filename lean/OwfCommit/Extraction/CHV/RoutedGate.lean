import OwfCommit.Extraction.CHV.GlobalPadding

/-! The sender may route the current public query using its own earlier
bank values. Each coherent control block applies a unitary to the sender
and active slot. No separate query input exposes the routing choice. -/
namespace OwfCommit.CHVRoutedGate
open Matrix CHVGlobalPadding
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {d : ℕ}
  (W : A → Type) [∀ a, Fintype (W a)] (a : A)
  (G : Rest W a → Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ)

def routed : Matrix (Space (d := d) W) (Space (d := d) W) ℂ :=
  (blockDiagonal G).submatrix (focus W a) (focus W a)

theorem gram (good : ∀ u, (G u)ᴴ * G u = 1) :
    (routed W a G)ᴴ * routed W a G = 1 := by
  rw [routed,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp only [good]
  have blocks : blockDiagonal (fun _ : Rest W a => (1 : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ)) = 1 := Matrix.blockDiagonal_one
  rw [blocks,Matrix.submatrix_one_equiv]

theorem on_sector (u : Rest W a) :
    routed W a G * inject W a u = inject W a u * G u := by
  rw [← lift_inject W a u (G u)]
  ext x j : 1
  have entry (k : Active (d := d) W a) : routed W a G x ((focus W a).symm (k,u)) =
      lift W a (G u) x ((focus W a).symm (k,u)) := by
    simp only [routed,lift,Matrix.submatrix_apply,Equiv.apply_symm_apply]
    rcases h : focus W a x with ⟨i,v⟩
    by_cases same : v = u
    · subst v
      simp [Matrix.blockDiagonal]
    · simp [Matrix.blockDiagonal,Matrix.one_apply_ne same,same]
  simp only [Matrix.mul_apply,inject,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact entry j

omit [∀ a, Fintype (W a)] in
theorem inactive (b : A) (diff : b ≠ a) {x y : Space (d := d) W} (moved : x.2 b ≠ y.2 b) :
    routed W a G x y = 0 := by
  have h : (focus W a x).2 ≠ (focus W a y).2 := fun eq =>
    moved (congrFun eq ⟨b,diff⟩)
  simp [routed,Matrix.blockDiagonal,h]

end
end OwfCommit.CHVRoutedGate
