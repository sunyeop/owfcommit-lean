import OwfCommit.Arguments.Reduction.MachineNPReverse
import OwfCommit.Arguments.Reduction.MachineNPPrepare
import OwfCommit.Arguments.Reduction.GridNPCompile
import OwfCommit.Arguments.Reduction.GridNPSim

/-!
# Equivalence of the two definitions of NP

A deterministic machine on padded certificates gives a uniform NAND circuit by a bounded
simulation. Conversely, a machine checks the certificate length, prepares the circuit
input and evaluates the gates. Both constructions preserve the binary relation on the
original statement and witness.
-/
namespace OwfCommit.MachineNP

open ArgumentReduction GridNP WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin UniformWordMachine

variable {R : Relation} (D : Verifier R)

theorem width_positive (x : Message) : 0 < width D x := Nat.succ_pos _

/-- Compute the padded certificate width from the statement alone. -/
theorem width_uniform : Computes List.length id (digits (width D)) := by
  have h : Fits (List.length (α := Bool)) id := self _
  exact plus h (WordAlgorithmMul.fuel h (WordAlgorithmLength.length h)
    D.coefficient D.degree) (number h 1)

/-- Compute the simulation length using the statement length and the public certificate
width. -/
theorem fuel_uniform (M : Machine) :
    Computes List.length id (digits fun x => M.fuel (x.length + width D x)) := by
  have h : Fits (List.length (α := Bool)) id := self _
  exact WordAlgorithmMul.fuel h
    (plus h (WordAlgorithmLength.length h) (width_uniform D)) M.coefficient M.degree

/-- Compile the bounded computation into a circuit and prove its answer correct for every
assignment to the input wires. -/
theorem of_prepared (A : Prepared D) : CircuitNP.IsNP R := by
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

/-- First prepare a machine on fixed-width certificates, then compile its computation to
uniform circuits. -/
theorem circuits_of_machine (h : IsNP R) : CircuitNP.IsNP R := by
  obtain ⟨V⟩ := h
  obtain ⟨A⟩ := prepare V
  exact of_prepared V A

/-- The machine and uniform-circuit definitions agree for every binary relation, including
the condition on all valid witness lengths. -/
theorem isNP_iff_uniform_circuits (Q : Relation) : IsNP Q ↔ CircuitNP.IsNP Q := ⟨circuits_of_machine,machine_of_circuits⟩

end OwfCommit.MachineNP
