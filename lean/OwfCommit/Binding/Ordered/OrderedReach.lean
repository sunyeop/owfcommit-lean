import OwfCommit.Binding.Ordered.OrderedRecorder
import OwfCommit.Recording.Coverage.MarkedDecomposition

/-! Reach probabilities of the source and root recorders along one
first-hit component. All probabilities include aborts. -/
namespace OwfCommit.OrderedReach

open NativeSenderOpening BranchExecution PrivateStopping TwoPhaseCommitment
open scoped Classical ENNReal
noncomputable section
variable (A : Schedule) (n : ℕ) (c : Fin (A.componentsPred n+1))
private abbrev active := componentActive A n c
private abbrev copy := MarkedDecomposition.componentCopies A n c
private abbrev reps := A.repetitionsPred n+1

/-- Exactly the preceding repetitions of this component could have stopped recording. -/
theorem preceding (j : Fin (reps A n)) :
    (activeSlots A n (active A n c) (copy A n c j).val).card = j.val := by
  let S := activeSlots A n (active A n c) (copy A n c j).val
  have order (a b : Fin (reps A n)) : (copy A n c a).val < (copy A n c b).val ↔ a.val < b.val := by
    change a.val + (reps A n)*c.val < b.val + (reps A n)*c.val ↔ _
    omega
  have member (x : ↥S) : (A.copies.pair n x.val).1 = c ∧ x.val.val < (copy A n c j).val := by
    simpa [S,activeSlots,active,componentActive] using x.property
  have reconstruct (x : ↥S) : copy A n c (A.copies.pair n x.val).2 = x.val := by
    apply (A.copies.pair n).injective
    change A.copies.pair n ((A.copies.pair n).symm _) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (member x).1.symm rfl
  let E : ↥S ≃ Fin j.val := {
    toFun x := ⟨(A.copies.pair n x.val).2.val,(order _ _).mp ((reconstruct x).symm ▸ (member x).2)⟩
    invFun k := ⟨copy A n c (k.castLT (k.isLt.trans j.isLt)),by
      change _ ∈ Finset.univ.filter _
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,active,componentActive,decide_eq_true_eq]
      exact ⟨by change (A.copies.pair n ((A.copies.pair n).symm _)).1 = c; rw [Equiv.apply_symm_apply],
        (order _ _).mpr k.isLt⟩⟩
    left_inv x := Subtype.ext (reconstruct x)
    right_inv k := by
      apply Fin.ext
      change (A.copies.pair n ((A.copies.pair n).symm _)).2.val = _
      rw [Equiv.apply_symm_apply]
      rfl
  }
  exact (Fintype.card_coe S).symm.trans ((Fintype.card_congr E).trans (Fintype.card_fin _))

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule)
  (choose : Predicate D A n) (normal : A.normal n = true)

abbrev reached (j : ℕ) := (noHitMass D A n R choose j (active A n c)).toReal

include normal

/-- At either instrument of repetition j, all previous branch comparisons
must have missed. The bound holds at any later clock as well. -/
theorem at_clock (j : Fin (reps A n)) (t : ℕ) (started : (copy A n c j).val*A.copies.span n ≤ t) :
    reached A n c D R choose t ≤ (1/2 : ℝ)^j.val := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le started
  have h := (noHit_mono D A n R (active A n c) choose _ extra).trans
    (noHitMass_le_active D A n R (active A n c) choose normal _ (copy A n c j).isLt.le)
  rw [preceding] at h
  simpa only [reached,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (by finiteness) h

omit normal in
private theorem geom (s : ℕ) : (∑ j : Fin s, (1/2 : ℝ)^j.val) = 2*(1-(1/2 : ℝ)^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    ring

/-- A common loss bound per live input can be charged against the
original branch weights without paying once for every repetition. -/
theorem total_charge (ticks : Fin (reps A n) → ℕ)
    (started : ∀ j, (copy A n c j).val*A.copies.span n ≤ ticks j)
    (charge : Fin (reps A n) → ℝ) {budget : ℝ} (pos : 0 ≤ budget)
    (paid : ∀ j, charge j ≤ reached A n c D R choose (ticks j)*budget) :
    (∑ j, charge j) ≤ 2*(1-(1/2 : ℝ)^(reps A n))*budget := by
  have h (j) := (paid j).trans (mul_le_mul_of_nonneg_right (at_clock A n c D R choose normal j (ticks j) (started j)) pos)
  simpa only [← Finset.sum_mul,geom] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

end
end OwfCommit.OrderedReach
