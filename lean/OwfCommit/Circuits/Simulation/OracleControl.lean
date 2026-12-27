import OwfCommit.Circuits.Simulation.OracleNative
import OwfCommit.Machines.WordAlgorithms.Array

/-!
# One-bit coherent control of reversible evaluation

Use a single evaluator on the control followed by the input. Its output
is the all-zero mask for control zero and f(x) for control one. The
compiler puts the control on a quantum input wire. The unary circuit
description is independent of both the control and the input.
-/
namespace OwfCommit.CircuitOracle

open Cslib.Quantum (Circuit ket inputState)
open CanonicalCircuit (Evaluated)
open FrontierCircuit.Control (Static)
open UniformTuringMachine (Polynomial computes_iff)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmBit (uniformBits byBit)
open WordAlgorithmArray (front)
open HonestImplementationBits (len)
open WordAlgorithmPair (pack)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmGrowth (Poly self const)
open CircuitBasis (publicFits)
open UniformTuringMachine (unary_iff)
open FrontierCircuit.Control (encode)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/-- A length n+1 circuit has a d(n)-qubit target. The unused length
zero member uses the all-zero mask at width d(0). -/
abbrev controlWidth (d : ℕ → ℕ) (m : ℕ) := d m.pred

def controlled (f : FunctionFamily d) : FunctionFamily (controlWidth d)
  | 0, _ => fun _ => false
  | n+1, x => fun i => x 0 && f n (Fin.tail x) i

def command {n : ℕ} (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

theorem command_list {n : ℕ} (b : Bool) (x : Bits n) :
    List.ofFn (command b x) = b :: List.ofFn x := by
  simp [command,List.ofFn_succ]

theorem controlled_at (f : FunctionFamily d) (n : ℕ) (b : Bool) (x : Bits n) :
    controlled f (n+1) (command b x) = (fun i => b && f n x i : Bits (d n)) := by
  simp [controlled,command,controlWidth]

def controlledWord (F : Message → Message) (w : Message) : Message :=
  if w.headD false then F w.tail else List.replicate (F w.tail).length false

theorem controlled_time (F : Message → Message) (h : Polynomial List.length id F) :
    Polynomial List.length id (controlledWord F) := by
  apply (computes_iff _).mpr
  have fit : Fits List.length (id : Message → Message) := WordAlgorithmGrowth.self _
  have T : Computes List.length id (fun w : Message => w.tail) :=
    WordAlgorithmSlice.discard _ id
  have W := T.seq ((((computes_iff F).mp h).restrict List.tail).raise (fits_of_computes T fit))
  exact byBit fit (front fit (identity _ _)) W (uniformBits fit (len fit W) false)

theorem controlled_evaluated (f : FunctionFamily d) (h : Evaluated f) :
    Evaluated (controlled f) := by
  obtain ⟨F,time,ok⟩ := h
  refine ⟨controlledWord F,controlled_time F time,?_⟩
  intro n x
  cases n with
  | zero =>
    have e := ok 0 (fun _ => false)
    rw [List.ofFn_zero] at e
    simp [controlledWord,controlled,controlWidth,e]
  | succ n =>
    have row : List.ofFn x = x 0 :: List.ofFn (Fin.tail x) := List.ofFn_succ
    rw [controlledWord,row,List.tail_cons,List.headD_cons,ok,controlled]
    cases x 0 <;> simp [controlWidth]

theorem compile_controlled (f : FunctionFamily d) (h : Evaluated f) :
    ∃ C : Static (controlWidth d), Realizes (controlled f) C :=
  compile (controlled f) (controlled_evaluated f h)

theorem Realizes.controlled_run {C : Static (controlWidth d)} (h : Realizes (controlled f) C)
    (n : ℕ) (b : Bool) (x : Bits n) (z : Bits (d n)) :
    Circuit.run (C.atSize (n+1))
        (inputState (C.wires (n+1)) (List.ofFn z ++ (b :: List.ofFn x))) =
      ket (inputState (C.wires (n+1))
        (List.ofFn (fun i => z i ^^ (b && f n x i)) ++ (b :: List.ofFn x))) := by
  have e := h.run (n+1) (command b x) z
  rw [command_list,controlled_at] at e
  exact e

/-- A unary n generator for the member indexed by n+1, with the original
output width d(n). No control bit is supplied to this generator. -/
theorem controlled_writer (C : Static (controlWidth d)) :
    Polynomial id (fun n => List.replicate n true)
      (fun n => pack (d n) (pack (C.extra (n+1)) (encode (C.code (n+1))))) := by
  apply (unary_iff _).mpr
  apply CircuitTMReverse.Uniform.of_computes
  have W := ((unary_iff _).mp C.writer).computes
  have N := plus publicFits (identity id (digits id)) (number publicFits 1)
  exact N.seq ((W.restrict Nat.succ).raise ((self id).add (const id 1)))

theorem controlled_polynomial (C : Static (controlWidth d)) :
    Poly id (fun n => C.size (n+1)) :=
  (C.polynomial.restrict Nat.succ).raise ((self id).add (const id 1))

end
end OwfCommit.CircuitOracle
