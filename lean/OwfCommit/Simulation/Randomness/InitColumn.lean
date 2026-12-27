import OwfCommit.Circuits.Gates.PhysicalGateSupport
import OwfCommit.Simulation.VerifierInput.Walk

/-! Column identities for writing a register into a zeroed interval.
An arbitrary continuation follows the addressed physical gate. -/
namespace OwfCommit.SimulatorCoinsInitColumn

open Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {q : ℕ}

theorem set_bit (v : Bits q) (i : Fin q) (a : Bool) :
    List.ofFn (Function.update v i a) = (List.ofFn v).set i.val a := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_ofFn,List.getElem_set]
    by_cases same : j = i.val
    · subst j
      simp
    · have ne : (⟨j,by simpa using hj⟩ : Fin q) ≠ i := fun eq => same (congrArg Fin.val eq)
      simp [Function.update_of_ne ne,Ne.symm same]

/-- The head of the blank interval is an actual qubit. Setting it changes
only that bit, leaving both surrounding bit strings untouched. -/
theorem blank (v : Bits q) (pre tail : List Bool) (shape : List.ofFn v = pre ++ false::tail) :
    ∃ i : Fin q, i.val = pre.length ∧ v i = false ∧
      ∀ a : Bool, List.ofFn (Function.update v i a) = pre ++ a::tail := by
  have existsBit : pre.length < (List.ofFn v).length := by
    rw [shape,List.length_append,List.length_cons]
    omega
  let i : Fin q := ⟨pre.length,by simpa using existsBit⟩
  have atHead : (List.ofFn v)[pre.length]'existsBit = false := by
    simp only [shape]
    rw [List.getElem_append_right le_rfl]
    simp
  rw [List.getElem_ofFn] at atHead
  refine ⟨i,rfl,atHead,fun a => ?_⟩
  rw [set_bit,shape,List.set_append_right _ _ le_rfl]
  simp

theorem x_step (rest : Steps q) (i : Fin q) (v : Bits q) (zero : v i = false)
    (a : Fin (2^q)) :
    run (stepOf (.x i) false :: rest) a (basis q v) =
      run rest a (basis q (Function.update v i true)) := by
  rw [run,Matrix.mul_apply,← (basis q).sum_comp]
  simp [x_entry,zero,mul_ite]

private theorem h_column (i : Fin q) (w v : Bits q) (zero : v i = false) :
    (hadamard i).val (basis q w) (basis q v) =
      ∑ b : Bool, if w = Function.update v i b then invSqrtTwo else 0 := by
  rw [h_entry]
  by_cases same : ∀ j : {j : Fin q // j ≠ i}, w j.val = v j.val
  · have eq : w = Function.update v i (w i) := by
      funext j
      by_cases ij : j = i
      · simp [ij]
      · rw [Function.update_of_ne ij]
        exact same ⟨j,ij⟩
    rw [ite_eq_left same,Finset.sum_eq_single_of_mem (w i) (Finset.mem_univ _)]
    · rw [ite_eq_left eq]
      simp [hMatrix,zero]
    · intro b _ ne
      exact ite_eq_right (fun h => ne (by simpa using (congrFun h i).symm))
  · rw [ite_eq_right same]
    symm
    apply Finset.sum_eq_zero
    intro b _
    apply ite_eq_right
    intro h
    apply same
    intro j
    rw [h,Function.update_of_ne j.property]

theorem h_step (rest : Steps q) (i : Fin q) (v : Bits q) (zero : v i = false)
    (a : Fin (2^q)) :
    run (stepOf (.h i) false :: rest) a (basis q v) =
      ∑ b : Bool, invSqrtTwo * run rest a (basis q (Function.update v i b)) := by
  rw [run,Matrix.mul_apply,← (basis q).sum_comp]
  simp only [step_forward,Local.denote,h_column i _ v zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [mul_comm]

end
end OwfCommit.SimulatorCoinsInitColumn
