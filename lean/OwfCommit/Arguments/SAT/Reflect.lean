import OwfCommit.Arguments.SAT.Edge
import OwfCommit.Arguments.SAT.Sound

/-! Recover a satisfying assignment from a successful binary cycle witness. -/
namespace OwfCommit.Sat

open HamiltonianProtocol ArgumentReduction DirectedHamiltonian
noncomputable section

variable {v c : ℕ}

theorem twice (i : Fin (lastIndex v c + 1)) : i + 1 + 1 ≠ i := by
  have big : 2 < lastIndex v c + 1 := by
    rw [length_eq,count,stride,Nat.succ_mul]
    omega
  intro e
  have h : (1 : Fin (lastIndex v c + 1)) + 1 = 0 :=
    add_left_cancel (a := i) (by rw [← add_assoc,e,add_zero])
  have h₁ : 1 % (lastIndex v c + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have h₂ : 2 % (lastIndex v c + 1) = 2 := Nat.mod_eq_of_lt big
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero,Fin.add_def,Fin.val_one',h₁,show 1+1 = 2 by decide,h₂] at hv
  omega

def walk {F : Formula v c} {π : Relabeling (lastIndex v c + 1)}
    (h : DirectedCycle (graph F) π) : Walk F := by
  let e := π.trans (index v c).symm
  let f := e.symm.trans ((Equiv.addRight 1).trans e)
  have forward (i) : f (e i) = e (i + 1) := by simp [f]
  refine ⟨f,?_,?_⟩
  · intro z
    obtain ⟨i,rfl⟩ := e.surjective z
    rw [forward,← graph_iff]
    simpa [e] using h i
  · intro z
    obtain ⟨i,rfl⟩ := e.surjective z
    rw [forward,forward]
    exact fun k => twice i (e.injective k)

theorem reflect (F : Formula v c) (h : HasWitness relation (statement F)) :
    ∃ s, Satisfies F s := by
  obtain ⟨w,hw⟩ := h
  unfold statement relation at hw
  rw [decodeGraph_encodeGraph] at hw
  cases he : decodeOrder (lastIndex v c) w with
  | none => simp [he] at hw
  | some π =>
    have cycle : DirectedCycle (graph F) π := by simpa [he] using hw
    exact sound (walk cycle)

end
end OwfCommit.Sat
