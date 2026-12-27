import OwfCommit.Arguments.Reduction.NPWitness
import OwfCommit.Arguments.Reduction.NPAssign
import OwfCommit.Arguments.Reduction.NPLiteral
import OwfCommit.Arguments.SAT.Statement
import OwfCommit.Arguments.SAT.Witness
import OwfCommit.Arguments.SAT.Reflect
import OwfCommit.Arguments.SAT.Preserve
import OwfCommit.Arguments.SAT.Machines

/-!
# From a uniform NP verifier to directed Hamiltonian cycle

The circuit gives a Boolean formula, and the formula gives a directed graph. A statement
determines the graph without access to a witness. For a valid witness the circuit values
give a satisfying assignment and hence a cyclic ordering of the graph.
-/
namespace OwfCommit.CircuitNP

open _root_.OwfCommit.Sat ArgumentReduction UniformDirectedCompiler
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmSlice

variable {R : Relation} (D : Verifier R)

/-- The binary encoding of the directed graph built from the verification circuit for `x`. -/
noncomputable def instanceWord (x : Message) := Sat.statement (formula (D.circuit x))

/-- The ordering obtained from the wire values when the circuit runs on the padded witness
`w`. -/
noncomputable def orderWord (x w : Message) :=
  Sat.witness (formula (D.circuit x)) (assign (D.circuit x) w)

/-- A fixed polynomial-time routine writes the graph on input `x`. -/
theorem instance_polynomial_time : Computes List.length id (instanceWord D) :=
  uniform_statement (uniform_formula D.uniform (r := List.length) (u := id)
    (x := id) (self _) (identity _ _))

/-- A fixed routine writes the ordering in time polynomial in the combined length of `x` and
`w`. -/
theorem cycle_polynomial_time : Computes (fun p : Message × Message => p.1.length + p.2.length)
    (fun p => joinWords p.1 p.2) (fun p => orderWord D p.1 p.2) := by
  let scale := fun p : Message × Message => p.1.length + p.2.length
  have input : Fits scale (fun p => joinWords p.1 p.2) :=
    joinBound (u := Prod.fst) (v := Prod.snd)
      ((self scale).mono fun _ => Nat.le_add_right _ _)
      ((self scale).mono fun _ => Nat.le_add_left _ _)
  obtain ⟨x,w⟩ := WordAlgorithmSlice.split (u := Prod.fst) (v := Prod.snd) input
  exact uniform_witness (uniform_formula D.uniform input x)
    (uniform_values D.uniform input x w)

/-- If the graph has a directed Hamiltonian cycle, then some witness for `x` exists. -/
theorem has_witness_of_cycle (x : Message) (h : HasWitness DirectedHamiltonian.relation (instanceWord D x)) :
    HasWitness R x :=
  (exists_assignment D x).mp (Sat.reflect _ h)

/-- For every valid input pair the computed ordering is a Hamiltonian cycle in the computed
graph. -/
theorem cycle_of_witness (x w : Message) (h : R x w) :
    DirectedHamiltonian.relation (instanceWord D x) (orderWord D x w) :=
  Sat.preserve _ _ (assign_sat D x w h)

/-- Realize both maps by two fixed machines. Their output words agree with the graph and
cycle constructions for every security parameter. -/
theorem witness_preserving_reduction : ∃ A : Compiler R,
    (∀ n x, A.toBinary.statement n x = instanceWord D x) ∧
    (∀ n x w, A.toBinary.witness n x w = orderWord D x w) :=
  machines_exact _ _ (instance_polynomial_time D) (cycle_polynomial_time D) (has_witness_of_cycle D) (cycle_of_witness D)

/-- Every relation with a uniform circuit verifier admits a witness-preserving compiler to
directed Hamiltonian cycle. -/
theorem compiler_of_isNP (h : IsNP R) : Nonempty (Compiler R) := by
  obtain ⟨V⟩ := h
  obtain ⟨A,_⟩ := witness_preserving_reduction V
  exact ⟨A⟩

end OwfCommit.CircuitNP
