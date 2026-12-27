import OwfCommit.Circuits.Wiring.Basic
import OwfCommit.Arguments.Graph.ProverResponseLaw

/-! A word on selected wires intertwines the basis insertion for any fixed
assignment of the spectator bits. -/
namespace OwfCommit.CircuitWiringInsert

open Matrix SimulatorCost FiniteGateSet
open CircuitWiring (rename run_rename)
open scoped Classical

set_option quotPrecheck false
set_option maxHeartbeats 650000

noncomputable section

variable {k n : ℕ} (e : Fin k ↪ Fin n) (F : Bits k → Bits n)
    (inside : ∀ x, F x ∘ e = x)
    (outside : ∀ x y i, i ∉ Set.range e → F x i = F y i)

/-- Insert logical basis coordinates into the physical layout. -/
def insert (inside : ∀ x, F x ∘ e = x) : Fin (2^k) ↪ Fin (2^n) where
  toFun j := basis n (F ((basis k).symm j))
  inj' := by
    have left : Function.LeftInverse (fun x : Bits n => x ∘ e) F := inside
    exact (basis n).injective.comp (left.injective.comp (basis k).symm.injective)

@[simp] theorem insert_basis (x : Bits k) :
    insert e F inside (basis k x) = basis n (F x) := by
  simp [insert]

theorem restrict_insert (j : Fin (2^k)) :
    (basis n).symm (insert e F inside j) ∘ e = (basis k).symm j := by
  simp [insert, inside]

include inside outside

/-- The occupied physical rows have exactly the initialized spectator bits. -/
theorem same_iff (a : Bits n) (x : Bits k) :
    (∀ i, i ∉ Set.range e → a i = F x i) ↔ a = F (a ∘ e) := by
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact (congrFun (inside (a ∘ e)) j).symm
    · exact (h i hi).trans (outside x (a ∘ e) i hi)
  · intro h i hi
    exact (congrFun h i).trans (outside (a ∘ e) x i hi)

theorem run_entry (W : List (Step gates (2^k))) (a : Bits n) (x : Bits k) :
    run (rename e W) (basis n a) (basis n (F x)) =
      if a = F (a ∘ e) then run W (basis k (a ∘ e)) (basis k x) else 0 := by
  simp only [run_rename, same_iff e F inside outside, inside]

theorem run_inside (W : List (Step gates (2^k))) (y x : Bits k) :
    run (rename e W) (basis n (F y)) (basis n (F x)) =
      run W (basis k y) (basis k x) := by
  simp only [run_entry e F inside outside, inside, ite_true]

/-- The restriction also holds on superpositions and entangled inputs. -/
theorem run_insert (W : List (Step gates (2^k))) :
    run (rename e W) * ProverResponseLaw.insert (insert e F inside) =
      ProverResponseLaw.insert (insert e F inside) * run W := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (basis n).surjective i
  obtain ⟨x,rfl⟩ := (basis k).surjective j
  have left : (run (rename e W) * ProverResponseLaw.insert (insert e F inside))
      (basis n a) (basis k x) = run (rename e W) (basis n a) (basis n (F x)) := by
    simp [Matrix.mul_apply, ProverResponseLaw.insert, mul_ite]
  rw [left, run_entry e F inside outside, Matrix.mul_apply]
  have determine (j : Fin (2^k)) (eq : basis n a = insert e F inside j) :
      j = basis k (a ∘ e) := by
    have h := restrict_insert e F inside j
    rw [← eq, Equiv.symm_apply_apply] at h
    rw [h, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single_of_mem (basis k (a ∘ e)) (Finset.mem_univ _)]
  · simp [ProverResponseLaw.insert, ite_mul]
  · intro j _ ne
    have diff : basis n a ≠ insert e F inside j := fun eq => ne (determine j eq)
    simp [ProverResponseLaw.insert,diff]

theorem run_column (W : List (Step gates (2^k))) (x y : Bits k)
    (local_column : ∀ b, run W (basis k b) (basis k x) = if b = y then 1 else 0)
    (a : Bits n) :
    run (rename e W) (basis n a) (basis n (F x)) = if a = F y then 1 else 0 := by
  rw [run_entry e F inside outside, local_column]
  by_cases h : a = F y
  · subst a
    simp [inside]
  · by_cases eq : a ∘ e = y
    · simp [eq,h]
    · simp [eq,h]

end
end OwfCommit.CircuitWiringInsert
