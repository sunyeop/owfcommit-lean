import OwfCommit.Circuits.GateLists.ClassicalAction

/-!
# Reading the measured output of a compiled word function

The measurement is Cslib's measurement of the entire quantum circuit.
The readout takes its first data-width bits and removes the end marker.
The initial state and the readout are independent of the computed function.
-/
namespace OwfCommit.CircuitClassical

open Cslib.Quantum (Circuit ket inputState inputState_append_replicate_false)
open FiniteGateSet (basis)
open FrontierCircuit (operator)
open FrontierCircuit.Control (Static)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {c : ℕ → ℕ} {f : Message → Message} {B : Static (data c)}

def read (B : Static (data c)) (n : ℕ) (y : Bits (B.wires n)) : Message :=
  CircuitNP.decode ((List.ofFn y).take (data c n))

def law (B : Static (data c)) (n : ℕ) (x : Bits n) : PMF Message :=
  (Circuit.measure (B.atSize n) ((basis _).symm (source B n x))).map (read B n)

theorem Correct.matrix (h : Correct f c B) (n : ℕ) (x : Bits n) (y : Bits (B.wires n)) :
    (Circuit.matrix (B.atSize n)).val y ((basis _).symm (source B n x)) =
      if y = (basis _).symm (target f B n x) then 1 else 0 := by
  simpa only [operator,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.eq_symm_apply]
    using h.entry n x (basis _ y)

theorem Correct.run (h : Correct f c B) (n : ℕ) (x : Bits n) :
    Circuit.run (B.atSize n) ((basis _).symm (source B n x)) =
      ket ((basis _).symm (target f B n x)) := by
  ext y
  rw [Circuit.run,Circuit.eval,Cslib.Quantum.unitaryEquiv_apply]
  simp [mulVec,dotProduct,h.matrix]

theorem Correct.measure (h : Correct f c B) (n : ℕ) (x : Bits n) :
    Circuit.measure (B.atSize n) ((basis _).symm (source B n x)) =
      PMF.pure ((basis _).symm (target f B n x)) := by
  ext y
  rw [Circuit.measure_apply,h.run]
  by_cases same : y = (basis _).symm (target f B n x) <;> simp [PMF.pure_apply,same,eq_comm]

theorem Correct.read_eq (h : Correct f c B) (n : ℕ) (x : Bits n) :
    read B n ((basis _).symm (target f B n x)) = f (List.ofFn x) := by
  have size : (List.ofFn (output f c n x)).length = data c n := by simp [data]
  rw [read,target_desc,List.append_assoc,← size,List.take_left,← slot_desc]
  exact h.decode n x

theorem Correct.law_eq (h : Correct f c B) (n : ℕ) (x : Bits n) :
    law B n x = PMF.pure (f (List.ofFn x)) := by
  rw [law,h.measure,PMF.pure_map,h.read_eq]

private theorem inputState_ofFn {n : ℕ} (x : Bits n) : inputState n (List.ofFn x) = x := by
  funext i
  simp [inputState,List.getD_eq_getElem?_getD]

theorem source_state (B : Static (data c)) (n : ℕ) (x : Bits n) :
    (basis _).symm (source B n x) =
      inputState (B.wires n) (List.replicate (data c n) false ++ List.ofFn x) := by
  rw [← inputState_append_replicate_false (n := B.extra n),← source_desc,inputState_ofFn]

theorem target_state (f : Message → Message) (B : Static (data c)) (n : ℕ) (x : Bits n) :
    (basis _).symm (target f B n x) =
      inputState (B.wires n) (List.ofFn (output f c n x) ++ List.ofFn x) := by
  rw [← inputState_append_replicate_false (n := B.extra n),← target_desc,inputState_ofFn]

/-- Direct Cslib statement. The input follows the clean data field, and
both basis strings are extended by zeros on all the remaining wires. -/
theorem Correct.native (h : Correct f c B) (n : ℕ) (x : Bits n) :
    Circuit.run (B.atSize n)
      (inputState (B.wires n) (List.replicate (data c n) false ++ List.ofFn x)) =
    ket (inputState (B.wires n) (List.ofFn (CircuitNP.seed (c n) (f (List.ofFn x))) ++ List.ofFn x)) := by
  simpa only [source_state,target_state,output] using h.run n x

/-- The exact unencoded words and the trailing delimiter, on inputs of
all lengths. This also covers the empty word and functions returning it. -/
theorem Correct.word (h : Correct f c B) (w : Message) :
    Circuit.run (B.atSize w.length)
      (inputState (B.wires w.length) (List.replicate (c w.length + 1) false ++ w)) =
    ket (inputState (B.wires w.length)
      ((f w ++ (true :: List.replicate (c w.length - (f w).length) false)) ++ w)) := by
  have padded := CircuitNP.seed_take (v := c w.length) (k := c w.length+1)
    (f w) (Nat.lt_succ_of_le (h.bound w)) le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn]),
    show c w.length + 1 - (f w).length - 1 = c w.length - (f w).length by omega] at padded
  have run := h.native w.length w.get
  rw [List.ofFn_get,padded] at run
  simpa only [data,Nat.zero_add,Nat.add_zero] using run

end
end OwfCommit.CircuitClassical
