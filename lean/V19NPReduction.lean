import V19NPWitness
import V19NPAssign
import V19NPLiteral
import V19SatStatement
import V19SatWitness
import V19SatReflect
import V19SatPreserve
import V19SatMachines

/-! The statement machine writes a graph using only the public input. The
witness machine writes a cyclic ordering in the directed graph codec. -/
namespace OwfCommit.V19NP

open V19Sat ArgumentReduction V19UniformDirectedCompiler
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofSlice

variable {R : Relation} (D : Verifier R)

noncomputable def instanceWord (x : Message) := V19Sat.statement (formula (D.circuit x))

noncomputable def orderWord (x w : Message) :=
  V19Sat.witness (formula (D.circuit x)) (assign (D.circuit x) w)

theorem public_time : Computes List.length id (instanceWord D) :=
  uniform_statement (uniform_formula D.uniform (r := List.length) (u := id)
    (x := id) (self _) (identity _ _))

theorem proof_time : Computes (fun p : Message × Message => p.1.length + p.2.length)
    (fun p => joinWords p.1 p.2) (fun p => orderWord D p.1 p.2) := by
  let scale := fun p : Message × Message => p.1.length + p.2.length
  have input : Fits scale (fun p => joinWords p.1 p.2) :=
    joinBound (u := Prod.fst) (v := Prod.snd)
      ((self scale).mono fun _ => Nat.le_add_right _ _)
      ((self scale).mono fun _ => Nat.le_add_left _ _)
  obtain ⟨x,w⟩ := V19RoutineProofSlice.split (u := Prod.fst) (v := Prod.snd) input
  exact uniform_witness (uniform_formula D.uniform input x)
    (uniform_values D.uniform input x w)

theorem backward (x : Message) (h : HasWitness DirectedHamiltonian.relation (instanceWord D x)) :
    HasWitness R x :=
  (exists_assignment D x).mp (V19Sat.reflect _ h)

theorem forward (x w : Message) (h : R x w) :
    DirectedHamiltonian.relation (instanceWord D x) (orderWord D x w) :=
  V19Sat.preserve _ _ (assign_sat D x w h)

theorem reduction : ∃ A : Compiler R,
    (∀ n x, A.toBinary.statement n x = instanceWord D x) ∧
    (∀ n x w, A.toBinary.witness n x w = orderWord D x w) :=
  machines_exact _ _ (public_time D) (proof_time D) (backward D) (forward D)

theorem compiler (h : IsNP R) : Nonempty (Compiler R) := by
  obtain ⟨V⟩ := h
  obtain ⟨A,_⟩ := reduction V
  exact ⟨A⟩

end OwfCommit.V19NP
