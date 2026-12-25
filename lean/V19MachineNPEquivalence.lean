import V19MachineNPReverse
import V19MachineNPPrepare
import V19GridNPCompile
import V19GridNPSim

/-! The verifier-circuit definition and the finite polynomial-time machine
definition describe the same polynomially balanced binary relations. -/
namespace OwfCommit.V19MachineNP

open ArgumentReduction V19GridNP V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19UniformWordMachine

variable {R : Relation} (D : Verifier R)

theorem width_positive (x : Message) : 0 < width D x := Nat.succ_pos _

theorem width_uniform : Computes List.length id (digits (width D)) := by
  have h : Fits (List.length (α := Bool)) id := self _
  exact plus h (V19RoutineProofMul.fuel h (V19RoutineProofLength.length h)
    D.coefficient D.degree) (number h 1)

theorem fuel_uniform (M : Machine) :
    Computes List.length id (digits fun x => M.fuel (x.length + width D x)) := by
  have h : Fits (List.length (α := Bool)) id := self _
  exact V19RoutineProofMul.fuel h
    (plus h (V19RoutineProofLength.length h) (width_uniform D)) M.coefficient M.degree

theorem of_prepared (A : Prepared D) : V19NP.IsNP R := by
  classical
  obtain ⟨α,fin,S,H⟩ := simulation A.machine.program
  let _ : Fintype α := fin
  let _ : Nonempty α := ⟨S.init none⟩
  have size : 0 < Fintype.card α := Fintype.card_pos
  let e : α ≃ Fin (Fintype.card α - 1 + 1) :=
    (Fintype.equivFin α).trans (finCongr (by omega))
  obtain ⟨v,C,U,cw,result⟩ := compile_grid S e (width_positive D)
    (width_uniform D) (fuel_uniform D A.machine)
  refine ⟨⟨v,C,U,?_,?_⟩⟩
  · intro x w h
    rw [cw]
    exact Nat.lt_succ_of_le (D.balanced x w h)
  · intro x a
    rw [result,cw]
    let y := (List.ofFn a).take (width D x)
    have le : width D x ≤ v x := (cw x) ▸ (C x).bound
    have len : y.length = width D x := by
      dsimp only [y]
      rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
    obtain ⟨b,t,run,ok⟩ := A.decides x y len
    have answer := H _ _ b t run
    exact (iff_of_eq (congrArg (· = true) answer)).trans ok

theorem of_machine (h : IsNP R) : V19NP.IsNP R := by
  obtain ⟨V⟩ := h
  obtain ⟨A⟩ := prepare V
  exact of_prepared V A

theorem equivalent (Q : Relation) : IsNP Q ↔ V19NP.IsNP Q := ⟨of_machine,of_circuit⟩

end OwfCommit.V19MachineNP
