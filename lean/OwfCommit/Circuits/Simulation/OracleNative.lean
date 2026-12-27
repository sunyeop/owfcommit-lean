import OwfCommit.Circuits.Simulation.OracleBase

/-!
# Exact Cslib action, including a second forward call

Logical x and z are physically arranged as z followed by x. All remaining
wires are initialized by Cslib's zero extension. The result is an equality
of vectors before measurement, with no input-dependent phase.
-/
namespace OwfCommit.CircuitOracle

open Cslib.Quantum (Circuit ket inputState inputState_append_replicate_false)
open FiniteGateSet (basis)
open CircuitBasis (input input_desc)
open FrontierCircuit (operator)
open FrontierCircuit.Control (Static)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {d : ℕ → ℕ} {f : FunctionFamily d} {B : Static d}

open private OwfCommit.CircuitClassical.inputState_ofFn from OwfCommit.Circuits.GateLists.Classical

theorem native_state (B : Static d) (n : ℕ) (x : Bits n) (z : Bits (d n)) :
    (basis _).symm (input (d n) (B.extra n) x (basis _ z)) =
      inputState (B.wires n) (List.ofFn z ++ List.ofFn x) := by
  have row : List.ofFn ((basis _).symm (input (d n) (B.extra n) x (basis _ z))) =
      List.ofFn z ++ List.ofFn x ++ List.replicate (B.extra n) false := by
    rw [input_desc,Equiv.symm_apply_apply]
  rw [← inputState_append_replicate_false (n := B.extra n),← row,
    OwfCommit.CircuitClassical.inputState_ofFn]

theorem Realizes.matrix (h : Realizes f B) (n : ℕ) (x : Bits n) (z : Bits (d n))
    (j : Bits (B.wires n)) :
    (Circuit.matrix (B.atSize n)).val j (inputState (B.wires n) (List.ofFn z ++ List.ofFn x)) =
      if j = inputState (B.wires n)
        (List.ofFn (fun i => z i ^^ f n x i) ++ List.ofFn x) then 1 else 0 := by
  have eq : (Circuit.matrix (B.atSize n)).val j
      ((basis _).symm (input (d n) (B.extra n) x (basis _ z))) =
        if j = (basis _).symm (input (d n) (B.extra n) x (addBits (f n x) (basis _ z)))
          then 1 else 0 := by
    simpa only [operator,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.eq_symm_apply]
      using h.entry n x (basis _ z) (basis _ j)
  rw [add_bits,native_state,native_state] at eq
  exact eq

theorem Realizes.run (h : Realizes f B) (n : ℕ) (x : Bits n) (z : Bits (d n)) :
    Circuit.run (B.atSize n) (inputState (B.wires n) (List.ofFn z ++ List.ofFn x)) =
      ket (inputState (B.wires n) (List.ofFn (fun i => z i ^^ f n x i) ++ List.ofFn x)) := by
  ext j
  rw [Circuit.run,Circuit.eval,Cslib.Quantum.unitaryEquiv_apply]
  simp [mulVec,dotProduct,h.matrix]

theorem Realizes.run_twice (h : Realizes f B) (n : ℕ) (x : Bits n) (z : Bits (d n)) :
    Circuit.run (B.atSize n ++ B.atSize n)
        (inputState (B.wires n) (List.ofFn z ++ List.ofFn x)) =
      ket (inputState (B.wires n) (List.ofFn z ++ List.ofFn x)) := by
  have e : (fun i => (z i ^^ f n x i) ^^ f n x i) = z := by
    funext i
    simp
  rw [Circuit.run,Circuit.eval_append,← Circuit.run,h.run,← Circuit.run,h.run,e]

end
end OwfCommit.CircuitOracle
