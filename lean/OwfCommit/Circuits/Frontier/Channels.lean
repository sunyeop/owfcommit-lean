import OwfCommit.Circuits.Frontier.Alphabet
import OwfCommit.Circuits.Frontier.Parser
import OwfCommit.Circuits.Control.DeferRun

/-!
# Frontier operators as joint channels

The isomorphism of bases is fixed once for each width. The equalities
below precede any classical decoding or averaging. They apply to arbitrary
operators on the data and the reference, with unrestricted reference size.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (Circuit)
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open CircuitDefer (Program E blank cost path block)
open RewindCircuit (extend)
open SimulatorCost (run)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {q s : ℕ}

def operator (C : Circuit q) : Operator (2^q) :=
  (Circuit.matrix C).val.submatrix (basis q).symm (basis q).symm

theorem operator_eq (w : Steps q) : operator (interpret w) = run w := by
  rw [operator, interpret_matrix]
  ext i j : 1
  simp

/-- A complete sweep circuit can be interpreted inside Frontier. The
cost of the active sublist is bounded by the charge for the full array. -/
def placedArray (C : CircuitGates.Circuit q) : Circuit q := interpret C.word

theorem placedArray_exact (C : CircuitGates.Circuit q) :
    Circuit.IsOver alphabet (placedArray C) ∧
    (placedArray C).length ≤ C.size ∧ operator (placedArray C) = C.matrix := by
  unfold placedArray
  rw [interpret_length, operator_eq]
  exact ⟨isOver _,C.word_length_le,C.exact_run⟩

/-- Projecting the history wires of an ordinary circuit. The last two
work wires are zero on every reachable branch of the compiled circuit. -/
def history (q : ℕ) (C : Circuit (q+s+2)) (r : ℕ) (ρ : Operator (2^q*r))
    (a b : Bits s) : Operator (2^q*r) :=
  let U := extend r (operator C)
  let Z := extend r (E q (blank s))
  block q a b r (U * (Z * ρ * Zᴴ) * Uᴴ)

def postpone (A : Program q s) : Circuit (q+s+2) :=
  interpret (CircuitDefer.compile A)

theorem history_eq (A : Program q s) (ok : CircuitDefer.Valid A)
    (r : ℕ) (ρ : Operator (2^q*r)) (a b : Bits s) :
    history q (postpone A) r ρ a b =
      extend r (path A a) * ρ * (extend r (path A b))ᴴ := by
  have p := CircuitDefer.deferred_block A ok (66 * cost A) le_rfl r ρ a b
  rw [CircuitDefer.deferred,CircuitDefer.circuit_matrix A _ le_rfl] at p
  rw [history,postpone,operator_eq]
  exact p

theorem postpone_exact (A : Program q s) (ok : CircuitDefer.Valid A) :
    Circuit.IsOver alphabet (postpone A) ∧ (postpone A).length ≤ 66 * cost A ∧
      ∀ r (ρ : Operator (2^q*r)) (a : Bits s),
        history q (postpone A) r ρ a a = CircuitDefer.measured A r ρ a := by
  refine ⟨isOver _, (interpret_length _).trans_le (CircuitDefer.compile_length A), ?_⟩
  intro r ρ a
  rw [history_eq A ok,CircuitDefer.measured_path]
  rfl

end
end OwfCommit.FrontierCircuit
