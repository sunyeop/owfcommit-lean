import OwfCommit.Circuits.Printing.Switch

/-!
# One simulation step with deferred disposal of its work wires

After routing the live register back, its temporary location is exactly
zero. Thus a nonzero observation there contributes a zero Kraus operator.
The high controls and the low work bits may have arbitrary outcomes.
-/
namespace OwfCommit.PrintedCircuit

open CHVStartupWirePadding (pairBasis padWord run_pad_entry)
open VerifierInputWalk (Steps)
open CircuitSimulatorTrace (coord initial outcome outcome_entry)
open CircuitGates (Circuit)
open SimulatorCost (run run_append)
open Matrix
open private OwfCommit.SZKPhaseLayout.binary_zero from OwfCommit.Simulation.Implementation.PhaseLayout

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

variable {p l w : ℕ}

def slot (p l w : ℕ) (c : Steps (p+w+2)) : Steps (p+l+(p+w+2)) :=
  swap p l w ++ later (p+l) c ++ swap p l w

theorem slot_entry (C : Circuit (p+w+2)) (i k : Fin (2^p)) (b : Fin (2^l))
    (a : Fin 4) (s : Fin (2^p)) (j : Fin (2^w)) :
    run (slot p l w C.word) (frame i b a s j)
        (frame k (0 : Fin (2^l)) 0 0 (0 : Fin (2^w))) =
      if s = 0 ∧ b = 0 then outcome C a j i k else 0 := by
  rw [slot,run_append,Matrix.mul_apply]
  simp only [swap_row,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [run_append,Matrix.mul_apply]
  simp only [swap_col,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [frame,frame,later_entry,outcome_entry]
  simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  have h : initial p w k = coord p w (0,k,0) := by
    change coord p w (0,k,PermutationDecoder.binary _ _) = _
    rw [OwfCommit.SZKPhaseLayout.binary_zero]
  rw [h,C.exact_run]

noncomputable def kraus (p l : ℕ) (u : Steps (p+l)) (b : Fin (2^l)) : Operator (2^p) :=
  fun i k => run u (pairBasis p l (i,b)) (pairBasis p l (k,0))

def link (p l w : ℕ) (c : Steps (p+w+2)) (u : Steps (p+l)) : Steps (p+l+(p+w+2)) :=
  slot p l w c ++ padWord (p+w+2) u

theorem link_entry (C : Circuit (p+w+2)) (u : Steps (p+l))
    (i k : Fin (2^p)) (b : Fin (2^l)) (a : Fin 4) (s : Fin (2^p)) (j : Fin (2^w)) :
    run (link p l w C.word u) (frame i b a s j)
        (frame k (0 : Fin (2^l)) 0 0 (0 : Fin (2^w))) =
      if s = 0 then (kraus p l u b * outcome C a j) i k else 0 := by
  rw [link,run_append,Matrix.mul_apply,← (pairBasis (p+l) (p+w+2)).sum_comp,
    Fintype.sum_prod_type]
  simp only [frame,run_pad_entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← (pairBasis p l).sum_comp,Fintype.sum_prod_type]
  change (∑ x : Fin (2^p), ∑ y : Fin (2^l),
    run u (pairBasis p l (i,b)) (pairBasis p l (x,y)) *
      run (slot p l w C.word) (frame x y a s j)
        (frame k (0 : Fin (2^l)) 0 0 (0 : Fin (2^w)))) = _
  by_cases h : s = 0
  · simp only [slot_entry,h,true_and,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Matrix.mul_apply,kraus]
  · simp only [slot_entry,h,false_and,ite_false,mul_zero,Finset.sum_const_zero]

end OwfCommit.PrintedCircuit
