import OwfCommit.Circuits.Frontier.Control
import OwfCommit.Circuits.Frontier.Ports
import OwfCommit.Machines.InstructionReading.Reverse

/-!
# A uniform inverse for each fixed-layout circuit

Reverse the finite list of legal gate addresses and toggle the adjoint
bit of every gate. The unary generator emits this list with the original
width and work-space fields. Thus erasure is a second legal circuit of
exactly the same size.
-/
namespace OwfCommit.CircuitLabel

open Matrix
open FrontierCircuit (operator program_eq operator_eq interpret_length)
open FrontierCircuit.Control (Static ofBlock ofBlock_eq)
open CircuitStandardControl (Block layout)
open CircuitInverter (sized_iff)
open CircuitBasis (publicFits)
open CircuitTMReverse (Uniform)
open InstructionReaderReverse (inverse inverse_map)
open WordAlgorithmPair (mk)
open SimulatorCost (backward run_backward)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2400

variable {q : ℕ → ℕ}

def backwards (D : Block q) : Block q where
  scratch := D.scratch
  gate n := backward (D.gate n)
  uniform := by
    obtain ⟨Q,S,U⟩ := D.fields
    apply Uniform.of_computes
    simp only [layout,backward,inverse_map]
    exact mk publicFits ((sized_iff _).mp Q)
      (mk publicFits ((sized_iff _).mp S) (inverse publicFits U))

def undo (B : Static q) : Static q := ofBlock (backwards B.block)

theorem undo_size (B : Static q) (n : ℕ) : (undo B).size n = B.size n := by
  rw [Static.size,Static.size,undo,ofBlock_eq,Static.atSize,program_eq,
    interpret_length,interpret_length]
  simp only [backwards,backward,List.length_map,List.length_reverse]
  rfl

def inverseCircuit (B : Static q) (n : ℕ) : Cslib.Quantum.Circuit (B.wires n) :=
  (undo B).atSize n

theorem inverse_over (B : Static q) (n : ℕ) :
    Cslib.Quantum.Circuit.IsOver FrontierCircuit.alphabet (inverseCircuit B n) :=
  (undo B).over n

theorem undo_operator (B : Static q) (n : ℕ) :
    operator (inverseCircuit B n) = (operator (B.atSize n))ᴴ := by
  change operator (FrontierCircuit.program (B.wires n)
      ((backward (B.block.gate n)).map GateStream.rawStep)) =
    (operator (FrontierCircuit.program (B.wires n) (B.code n)))ᴴ
  rw [FrontierCircuit.parse_emit,program_eq,operator_eq,operator_eq]
  exact run_backward (B.block.gate n)

theorem undo_left (B : Static q) (n : ℕ) :
    operator (inverseCircuit B n) * operator (B.atSize n) = 1 := by
  rw [undo_operator]
  exact Unitary.coe_star_mul_self (FrontierCircuit.Ports.unitary (B.atSize n))

theorem undo_right (B : Static q) (n : ℕ) :
    operator (B.atSize n) * operator (inverseCircuit B n) = 1 := by
  rw [undo_operator]
  exact Unitary.coe_mul_star_self (FrontierCircuit.Ports.unitary (B.atSize n))

end
end OwfCommit.CircuitLabel
