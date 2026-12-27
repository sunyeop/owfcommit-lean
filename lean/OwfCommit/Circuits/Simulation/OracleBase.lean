import OwfCommit.Circuits.GateLists.ClassicalTranslation
import OwfCommit.Circuits.Uniform.Canonical

/-!
# Reversible evaluation at exactly the output width

The online writer directly addresses the d(n) target wires. There is no
output delimiter. The output length is obtained by running the evaluator
and counting its output bits. The static circuit generator receives unary
n alone, so it never needs the value of the quantum input.
-/
namespace OwfCommit.CircuitOracle

open Cslib.Quantum (Circuit)
open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open SimulatorCoinsInitWord (write)
open CircuitClassical (shift shift_eq shift_comm shift_zero shift_shift write_shift)
open CircuitBasis (input)
open CanonicalCircuit (Evaluated)
open CircuitStandardControl (Operations Generated Query length bytes describe fit)
open FrontierCircuit (operator operator_eq alphabet)
open FrontierCircuit.Control (Static ofGenerated ofGenerated_eq)
open WordAlgorithmCalc (Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmFlush (fits_of_computes)
open ProverResponseLaw (insert)
open SimulatorCost (run)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable {m : ℕ} {d : ℕ → ℕ}

open private OwfCommit.SimulatorCoinsInit.write_column from OwfCommit.Simulation.Randomness.Init

private theorem clean (z : Bits m) (j : Fin (2^m)) :
    run (write m 0 (List.ofFn z)) j (zeroBasis m) = if j = basis m z then 1 else 0 := by
  obtain ⟨u,shape,rest⟩ := OwfCommit.SimulatorCoinsInit.write_column
    (fun _ : Fin m => false) [] (List.ofFn z) [] (by simp)
  have e : u = z := List.ofFn_injective (by simpa using shape)
  simpa [zeroBasis,e,run,Matrix.one_apply] using rest [] j

/-- The permutation and its matrix on the target register alone. -/
def addBits (z : Bits m) := shift m (basis m z)

def addMatrix (z : Bits m) : Operator (2^m) :=
  fun j i => if j = addBits z i then 1 else 0

theorem add_bits (z a : Bits m) :
    addBits z (basis m a) = basis m (fun i => a i ^^ z i) := by
  rw [addBits,shift_comm,shift_eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem add_twice (z : Bits m) (i : Fin (2^m)) : addBits z (addBits z i) = i :=
  shift_shift _ _

theorem write_eq (z : Bits m) : run (write m 0 (List.ofFn z)) = addMatrix z := by
  ext j i : 1
  obtain ⟨k,rfl⟩ := (shift m i).surjective j
  have same := write_shift i k (zeroBasis m) 0 (List.ofFn z)
  rw [shift_zero] at same
  rw [same,addMatrix,addBits,shift_comm (basis m z) i]
  simp only [(shift m i).injective.eq_iff]
  exact clean z k

def issued (f : FunctionFamily d) : Operations d :=
  fun n x => write (d n) 0 (List.ofFn (f n x))

theorem generated (f : FunctionFamily d) (h : Evaluated f) : Generated (issued f) := by
  obtain ⟨F,time,ok⟩ := h
  have A := (UniformTuringMachine.computes_iff F).mp time
  have U : Computes length bytes (fun x => List.ofFn (f x.1 x.2)) :=
    ((A.restrict bytes).raise fit).output (fun x => ok x.1 x.2)
  have D := HonestImplementationBits.width (n := fun x : Query => d x.1)
    (y := fun x => f x.1 x.2) fit U
  have G := SimulatorCoinsInitCommands.headerCommands fit D (WordAlgorithmJoin.number fit 0) U
  have p : Computes length bytes (describe (issued f)) := WordAlgorithmPair.mk fit D G
  exact (CircuitTMReverse.transduces_iff _ _ _).mpr
    (WordAlgorithmRelease.machine p (fits_of_computes p fit))

/-- On every input the same static circuit acts on all target columns,
retains the input and restores every temporary wire. -/
structure Realizes (f : FunctionFamily d) (B : Static d) : Prop where
  action : ∀ n (x : Bits n), operator (B.atSize n) * insert (input (d n) (B.extra n) x) =
    insert (input (d n) (B.extra n) x) * addMatrix (f n x)
  polynomial : Poly id B.size
  gates : ∀ n, Circuit.IsOver alphabet (B.atSize n)

theorem compile (f : FunctionFamily d) (h : Evaluated f) : ∃ B : Static d, Realizes f B := by
  obtain ⟨B,ok,cost,gates⟩ :=
    FrontierCircuit.Control.compile (ofGenerated (issued f) (generated f h))
  refine ⟨B,?_,cost,gates⟩
  intro n x
  rw [ok n x,ofGenerated_eq,operator_eq,issued,write_eq]

variable {f : FunctionFamily d} {B : Static d}

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem Realizes.entry (h : Realizes f B) (n : ℕ) (x : Bits n)
    (i : Fin (2^d n)) (j : Fin (2^B.wires n)) :
    operator (B.atSize n) j (input (d n) (B.extra n) x i) =
      if j = input (d n) (B.extra n) x (addBits (f n x) i) then 1 else 0 := by
  rw [← OwfCommit.NativeResponseSectors.multiply_insert (operator (B.atSize n))
    (input (d n) (B.extra n) x) j i,h.action n x,Matrix.mul_apply]
  simp only [addMatrix,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end
end OwfCommit.CircuitOracle
