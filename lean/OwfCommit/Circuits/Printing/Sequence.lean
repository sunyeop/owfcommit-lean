import OwfCommit.Circuits.Printing.Flat

/-!
# Deferring all workspace traces to a single final partial trace

The proof holds on arbitrary joint operators. There is no dimension
restriction on the inaccessible reference and no renormalization.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction SequentialVerifier Matrix
open CHVStartupWirePadding (pairBasis)
open CircuitGates (Circuit)
open CircuitSimulatorTrace (coord outcome instrument sum_outcomes)
open CircuitSimulatorSource (act act_mul act_sum)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {p w r : ℕ}

namespace Flat

def apply (U : Flat p) (ρ : JointOperator (2^p) r) := ∑ b, act (U.K b) ρ

theorem apply_empty (ρ : JointOperator (2^p) r) : (empty p).apply ρ = ρ := by
  have K₀ (b : Fin 1) : (empty p).K b = 1 := by
    ext i k : 1
    change (1 : Operator (2^(p+0))) (pairBasis p 0 (i,b)) (pairBasis p 0 (k,0)) = _
    simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,
      Subsingleton.elim b (0 : Fin 1),and_true]
  change (∑ b : Fin 1, act ((empty p).K b) ρ) = ρ
  simp only [Fintype.sum_unique,K₀,act,Matrix.one_kronecker_one,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

private theorem next_term (C : Circuit (p+w+2)) (U : Flat p)
    (ρ : JointOperator (2^p) r) (b : Fin (2^U.extra)) (a : Fin 4) (s : Fin (2^p))
    (j : Fin (2^w)) :
    act ((prepend C U).K (pairBasis U.extra (p+w+2) (b,coord p w (a,s,j)))) ρ =
      if s = 0 then act (U.K b) (act (outcome C a j) ρ) else 0 := by
  rw [prepend_operator]
  split
  · rw [act_mul]
  · simp [act]

theorem apply_prepend (C : Circuit (p+w+2)) (U : Flat p) (ρ : JointOperator (2^p) r) :
    (prepend C U).apply ρ = U.apply ((instrument (p := p) (w := w) C).branch () ρ) := by
  change (∑ b : Fin (2^(U.extra+(p+w+2))), act ((prepend C U).K b) ρ) = _
  rw [← (pairBasis U.extra (p+w+2)).sum_comp,Fintype.sum_prod_type,apply,sum_outcomes]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (coord p w).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,next_term,act_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end Flat

structure Block (p : ℕ) where
  low : ℕ
  array : Circuit (p+low+2)

namespace Block

def width (C : Block p) := p+C.low+2

def branch (C : Block p) := instrument (p := p) (w := C.low) C.array

def combine : List (Block p) → Flat p
  | [] => Flat.empty p
  | C::t => Flat.prepend C.array (combine t)

theorem extra (l : List (Block p)) : (combine l).extra = (l.map width).sum := by
  induction l with
  | nil => rfl
  | cons C t ih =>
    simp only [combine,Flat.prepend,ih,List.map_cons,List.sum_cons,width]
    exact Nat.add_comm _ _

theorem exact (l : List (Block p)) (ρ : JointOperator (2^p) r) :
    (combine l).apply ρ = (SequentialVerifier.sequence (l.map branch)).branch () ρ := by
  induction l generalizing ρ with
  | nil => simp [combine,Flat.apply_empty,SequentialVerifier.sequence]
  | cons C t ih =>
    simp only [combine,Flat.apply_prepend,List.map_cons,SequentialVerifier.sequence,thenDo_branch,ih]
    rfl

end Block
end
end OwfCommit.PrintedCircuit
