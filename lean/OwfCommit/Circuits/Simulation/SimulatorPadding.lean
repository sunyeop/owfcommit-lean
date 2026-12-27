import OwfCommit.Circuits.Simulation.SimulatorTrace
import OwfCommit.Circuits.Simulation.Born

/-!
# The width can be fixed before reading the graph

Adding unused low wires preserves the complete joint instrument on
the private register. This permits a worst-case width depending only
on public size, even when the emitted program has data-dependent width.
-/
namespace OwfCommit.CircuitSimulatorTrace

open ClassicalInteraction Matrix SimulatorCost
open CircuitGates (Circuit)
open CHVStartupWirePadding (pairBasis pairBasis_apply run_pad_entry)
open CircuitBorn (widen widen_add)
open FiniteGateSet (gates)
open private OwfCommit.SZKPhaseLayout.binary_zero from OwfCommit.Simulation.Implementation.PhaseLayout

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {p w q s m r : ℕ}

private theorem entry {n : ℕ} (L : List (Step gates (2^q))) (h : q+s = n)
    (i j : Fin (2^q)) (u v : Fin (2^s)) :
    run (widen L (show q ≤ n by omega))
      (Fin.cast (congrArg (fun b : ℕ => 2^b) h) (pairBasis q s (i,u)))
      (Fin.cast (congrArg (fun b : ℕ => 2^b) h) (pairBasis q s (j,v))) =
      if u = v then run L i j else 0 := by
  subst n
  rw [widen_add]
  exact run_pad_entry s L i j u v

private theorem suffix (a : Fin 4) (i : Fin (2^p)) (j : Fin (2^w)) (k : Fin (2^s)) :
    coord p (w+s) (a,i,pairBasis w s (j,k)) =
      Fin.cast (congrArg (fun b : ℕ => 2^b) (show p+w+2+s = p+(w+s)+2 by omega))
        (pairBasis (p+w+2) s (coord p w (a,i,j),k)) := by
  apply Fin.ext
  change (pairBasis w s (j,k)).val + 2^(w+s)*i.val + 2^p*2^(w+s)*a.val =
    (pairBasis (p+w+2) s (coord p w (a,i,j),k)).val
  simp only [pairBasis_apply,CanonicalFlagCoordinates.basis_append_val,
    Equiv.apply_symm_apply,pow_add]
  change j.val*2^s+k.val + 2^w*2^s*i.val + 2^p*(2^w*2^s)*a.val =
    (j.val + 2^w*i.val + 2^p*2^w*a.val)*2^s + k.val
  ring

private theorem initial_suffix (i : Fin (2^p)) (w s : ℕ) :
    initial p (w+s) i =
      Fin.cast (congrArg (fun b : ℕ => 2^b) (show p+w+2+s = p+(w+s)+2 by omega))
        (pairBasis (p+w+2) s (initial p w i,0)) := by
  have z : pairBasis w s (0,0) = 0 := by
    apply Fin.ext
    simp [pairBasis_apply,CanonicalFlagCoordinates.basis_append_val]
  change coord p (w+s) (0,i,PermutationDecoder.binary _ _) =
    Fin.cast _ (pairBasis (p+w+2) s (coord p w (0,i,PermutationDecoder.binary _ _),0))
  rw [OwfCommit.SZKPhaseLayout.binary_zero,OwfCommit.SZKPhaseLayout.binary_zero,← z,suffix]

def outcome (C : Circuit (p+w+2)) (a : Fin 4) (j : Fin (2^w)) : Operator (2^p) :=
  slice (p := p) a j * (C.matrix * prepare p w)

theorem outcome_entry (C : Circuit (p+w+2)) (a : Fin 4) (j : Fin (2^w))
    (i k : Fin (2^p)) :
    outcome C a j i k = C.matrix (coord p w (a,i,j)) (initial p w k) := by
  simp [outcome,Matrix.mul_apply,slice,prepare,ProverResponseLaw.insert,ite_mul,mul_ite]

theorem outcome_widen (C : Circuit (p+w+2)) (B : Circuit (p+(w+s)+2))
    (eq : B.word = widen C.word (by omega)) (a : Fin 4) (j : Fin (2^w)) (k : Fin (2^s)) :
    outcome B a (pairBasis w s (j,k)) = if k = 0 then outcome C a j else 0 := by
  ext i l : 1
  rw [outcome_entry,initial_suffix,suffix,← B.exact_run,eq,
    entry (s := s) C.word (show p+w+2+s = p+(w+s)+2 by omega),C.exact_run]
  split <;> simp only [outcome_entry,Matrix.zero_apply]

theorem sum_outcomes (C : Circuit (p+w+2)) (ρ : JointOperator (2^p) r) :
    (instrument (p := p) (w := w) C).branch () ρ =
      ∑ a : Fin 4, ∑ j : Fin (2^w),
        extendReference _ r (outcome C a j) * ρ * (extendReference _ r (outcome C a j))ᴴ := by
  let f (a : Fin 4) (j : Fin (2^w)) :=
    extendReference _ r (outcome C a j) * ρ * (extendReference _ r (outcome C a j))ᴴ
  change (∑ i : Fin (4*2^w), f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) = _
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply,f]

theorem branch_widen (C : Circuit (p+w+2)) (B : Circuit (p+m+2)) (le : w ≤ m)
    (eq : B.word = widen C.word (by omega)) (ρ : JointOperator (2^p) r) :
    (instrument (p := p) (w := m) B).branch () ρ =
      (instrument (p := p) (w := w) C).branch () ρ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [sum_outcomes,sum_outcomes]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (pairBasis w s).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem (0 : Fin (2^s)) (Finset.mem_univ _)]
  · rw [outcome_widen C B eq,ite_eq_left rfl]
  · intro k _ ne
    rw [outcome_widen C B eq,ite_eq_right ne]
    simp

end
end OwfCommit.CircuitSimulatorTrace
