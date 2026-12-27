import OwfCommit.Circuits.Simulation.Oracle
import OwfCommit.Simulation.RetainedFields

/-!
# Physical readout of any uniformly computable field

Start with a private register of n qubits. The generated circuit places
the field first and the clean work qubits last. Measure the field in the
computational basis and discard the work. All work outcomes are included.
The private register is retained, including coherences within each label.
-/
namespace OwfCommit.CircuitReadout

open ClassicalInteraction Matrix OutputChannel
open FiniteGateSet (basis)
open CircuitBasis (input)
open FrontierCircuit (operator)
open FrontierCircuit.Control (Static)
open CircuitOracle (Realizes addBits add_bits)
open CHVStartupWirePadding (pairBasis)
open RetainedView (record)
open RewindCircuit (Rect)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

variable {d : ℕ → ℕ} (f : FunctionFamily d) (B : Static d) (n : ℕ)

def field (i : Fin (2^n)) : Fin (2^d n) := basis _ (f n ((basis n).symm i))

def zero (p : ℕ) : Fin (2^p) := basis p (fun _ => false)

def coords (j : Fin (2^B.wires n)) : Fin (2^n) × Fin (2^d n) × Fin (2^B.extra n) :=
  let p := (pairBasis (d n) (n+B.extra n)).symm j
  let t := (pairBasis n (B.extra n)).symm p.2
  (t.1,p.1,t.2)

theorem coords_input (i : Fin (2^n)) (a : Fin (2^d n)) :
    coords B n (input (d n) (B.extra n) ((basis n).symm i) a) =
      (i,a,zero (B.extra n)) := by
  have eq : basis _ (Fin.append ((basis n).symm i) (fun _ : Fin (B.extra n) => false)) =
      pairBasis n (B.extra n) (i,zero (B.extra n)) := by
    rw [CHVStartupWirePadding.pairBasis_apply,zero,Equiv.symm_apply_apply]
  simp only [coords,input,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,eq]

def prepare : Rect (2^n) (2^B.wires n) :=
  fun j i => if j = input (d n) (B.extra n) ((basis n).symm i) (zero (d n)) then 1 else 0

variable {f B}

theorem coherent (h : Realizes f B) (j : Fin (2^B.wires n)) (i : Fin (2^n)) :
    (operator (B.atSize n) * prepare B n) j i =
      if j = input (d n) (B.extra n) ((basis n).symm i) (field f n i) then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [prepare,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [h.entry]
  simp [zero,add_bits,field]

variable (B)

def measure (c : Fin (2^d n)) (u : Fin (2^B.extra n)) :
    Rect (2^B.wires n) (2^n * 2^d n) :=
  fun i j =>
    let z := coords B n j
    if i = finProdFinEquiv (z.1,c) ∧ c = z.2.1 ∧ u = z.2.2 then 1 else 0

def kraus (c : Fin (2^d n)) (u : Fin (2^B.extra n)) : Rect (2^n) (2^n * 2^d n) :=
  measure B n c u * (operator (B.atSize n) * prepare B n)

variable {B}

theorem kraus_eq (h : Realizes f B) (c : Fin (2^d n)) (u : Fin (2^B.extra n)) :
    kraus B n c u =
      if u = zero (B.extra n) then (record (field f n)).kraus c else 0 := by
  ext i j : 1
  rw [kraus,Matrix.mul_apply]
  simp only [coherent n h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,measure,coords_input]
  by_cases hu : u = zero (B.extra n)
  · rw [ite_eq_left hu]
    change (if i = finProdFinEquiv (j,c) ∧ c = field f n j ∧ u = zero (B.extra n)
      then (1 : ℂ) else 0) = if i = finProdFinEquiv (j,c) ∧ c = field f n j then 1 else 0
    simp [hu]
  · simp [hu]

end
end OwfCommit.CircuitReadout
