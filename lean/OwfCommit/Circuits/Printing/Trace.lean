import OwfCommit.Circuits.Printing.Channel

/-!
# Trace every wire after a chosen prefix

The auxiliary input is an arbitrary computational basis label. If the
last wires return to their starting label, they have no effect on the
reduced operator. This is an unconditional partial trace.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction Matrix
open CHVStartupWirePadding (pairBasis)
open CircuitSimulatorSource (act)
open FrontierCircuit (operator)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000

variable {p l a m q r : ℕ}

def port (h : p+l = q) (i : Fin (2^p)) (j : Fin (2^l)) :=
  Fin.cast (congrArg (fun k : ℕ => 2^k) h) (pairBasis p l (i,j))

def sector (h : p+l = q) (U : Operator (2^q)) (b z : Fin (2^l)) : Operator (2^p) :=
  fun i j => U (port h i b) (port h j z)

def reduce (h : p+l = q) (U : Operator (2^q)) (z : Fin (2^l))
    (ρ : JointOperator (2^p) r) : JointOperator (2^p) r :=
  ∑ b, act (sector h U b z) ρ

theorem reduce_channel (C : Circuit (p+l)) (ρ : JointOperator (2^p) r) :
    reduce rfl (operator C) (0 : Fin (2^l)) ρ = (channel p l C).branch () ρ := by
  rfl

theorem port_assoc (h : p+(l+a) = q) (e : p+l+a = q)
    (i : Fin (2^p)) (b : Fin (2^l)) (z : Fin (2^a)) :
    port h i (pairBasis l a (b,z)) = port e (pairBasis p l (i,b)) z := by
  simp only [port,rebracket,Fin.cast_cast]

theorem reduce_more (h : p+(l+a) = q) (u : p+l = m) (e : p+l+a = q)
    (U : Operator (2^q)) (V : Operator (2^(m))) (z : Fin (2^a))
    (exact : ∀ i j v, U (port e i v) (port e j z) =
      if v = z then V (Fin.cast (congrArg (fun k : ℕ => 2^k) u) i)
        (Fin.cast (congrArg (fun k : ℕ => 2^k) u) j) else 0)
    (b : Fin (2^l)) (ρ : JointOperator (2^p) r) :
    reduce h U (pairBasis l a (b,z)) ρ = reduce u V b ρ := by
  have slice (c : Fin (2^l)) (v : Fin (2^a)) :
      sector h U (pairBasis l a (c,v)) (pairBasis l a (b,z)) =
      if v = z then sector u V c b else 0 := by
    ext i j : 1
    rw [sector,port_assoc h e,port_assoc h e,exact]
    split <;> rfl
  rw [reduce,← (pairBasis l a).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _),slice,ite_eq_left rfl]
  intro v _ ne
  rw [slice,ite_eq_right ne]
  simp [act]

end
end OwfCommit.PrintedCircuit.Static
