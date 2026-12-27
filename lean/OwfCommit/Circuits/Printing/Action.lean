import OwfCommit.Circuits.Printing.Family

/-!
# Feeding a classical word into the fixed family

Interaction with the unknown state is allowed throughout. The
column identity proves that work wires are reset without a test,
and that the original public word is returned coherently.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction Matrix
open CHVStartupWirePadding (pairBasis)
open CircuitStandardControl (Block Operations)
open FrontierCircuit (operator operator_eq)
open CircuitBasis (input)
open Family (seed)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000

variable {q : ℕ → ℕ} {B : CircuitStandardControl.Block q} {W : Operations q} (h : B.Implements W)
  {n p r : ℕ} (x : Bits n)

include h in
theorem column (i j : Fin (2^(q n))) (v : Fin (2^(n+B.scratch n))) :
    operator ((board B).device n)
        (pairBasis _ _ (i,v)) (pairBasis _ _ (j,seed x (B.scratch n))) =
      if v = seed x (B.scratch n) then SimulatorCost.run (W n x) i j else 0 := by
  have e := congrArg (fun M : RewindCircuit.Rect (2^(q n)) (2^(q n+(n+B.scratch n))) =>
    M (pairBasis _ _ (i,v)) j) (h n x)
  dsimp only [board]
  rw [operator_eq]
  simp only [mul_apply,ProverResponseLaw.insert,input,Function.Embedding.coeFn_mk,
    (pairBasis _ _).injective.eq_iff,Prod.mk.injEq,ite_and,mul_ite,mul_one,mul_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,
    ite_true] at e
  exact e

theorem port_cast {p l a m : ℕ} (h : p+l = m) (i : Fin (2^(p+l))) (v : Fin (2^a)) :
    port (congrArg (· + a) h) i v =
      pairBasis m a (Fin.cast (congrArg (fun t : ℕ => 2^t) h) i,v) := by
  subst m
  rfl

include h in
theorem run_eq (le : p ≤ q n) (ρ : JointOperator (2^p) r) :
    (board B).run x ρ =
      some (reduce (Nat.add_sub_of_le le) (SimulatorCost.run (W n x)) 0 ρ) := by
  dsimp only [Family.run,board]
  rw [dite_eq_left le]
  apply congrArg some
  refine reduce_more _ (Nat.add_sub_of_le le)
    (congrArg (· + (n+B.scratch n)) (Nat.add_sub_of_le le)) _ _ _ ?_ _ _
  intro i j v
  rw [port_cast (Nat.add_sub_of_le le),port_cast (Nat.add_sub_of_le le)]
  exact column h x _ _ _

end
end OwfCommit.PrintedCircuit.Static
