import OwfCommit.Strings.External.TailBase
import OwfCommit.Arguments.Provers.StreamGraphScore

/-!
# Two independent padded draws cover every admissible position

A position is sampled first. A later draw is clamped to the legal
lengths strictly above this position. A length can have many preimages,
but one per position suffices when all scores are nonnegative.
-/
namespace OwfCommit.LengthAverage
open StringCommitment (indexWidth)
open LengthTail (Length choose choose_surjective)
open NPStreamGraphScore (scoreMean)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
variable (u : ℕ) (v : ∀ i : Fin u, Length u i.val → ℝ)

/-- At a real position, average over the uniform tape used to choose the
count. A position outside the upper bound contributes zero. -/
def row (j : Fin (2^indexWidth u)) : ℝ :=
  if h : j.val < u then
    scoreMean (PMF.uniformOfFintype (Bits (indexWidth u))) (fun z => v ⟨j.val,h⟩ (choose ⟨j.val,h⟩ z))
  else 0

/-- Average the conditional scores over all padded position indices. -/
def mean : ℝ :=
  scoreMean (PMF.uniformOfFintype (Fin (2^indexWidth u))) (row u v)

theorem room : u ≤ 2^indexWidth u :=
  (Nat.le_succ u).trans (Nat.le_pow_clog Nat.one_lt_two (u+1))

private theorem uniform_sum {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (Fintype.card X : ℝ) * scoreMean (PMF.uniformOfFintype X) f = ∑ x, f x := by
  rw [scoreMean,tsum_fintype]
  simp only [PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← Finset.mul_sum,← mul_assoc]
  rw [mul_inv_cancel₀ (by positivity),one_mul]

theorem row_sum (i : Fin u) :
    (2^indexWidth u : ℝ) * row u v (Fin.castLE (room u) i) =
      ∑ z : Bits (indexWidth u), v i (choose i z) := by
  rw [row,dite_eq_left (show (Fin.castLE (room u) i).val < u from i.isLt)]
  have h := uniform_sum (fun z : Bits (indexWidth u) => v i (choose i z))
  rw [Fintype.card_congr (basis _),Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem mean_sum : (2^indexWidth u : ℝ) * mean u v = ∑ j, row u v j := by
  have h := uniform_sum (row u v)
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

variable (nonneg : ∀ i l, 0 ≤ v i l)
include nonneg

theorem row_nonneg (j : Fin (2^indexWidth u)) : 0 ≤ row u v j := by
  rw [row]
  split
  · exact tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (nonneg _ _)
  · exact le_rfl

theorem mean_nonneg : 0 ≤ mean u v :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (row_nonneg u v nonneg _)

/-- Choose one tape giving the specified count and drop the other
nonnegative summands. -/
theorem row_bound (i : Fin u) (l : Length u i.val) :
    v i l ≤ (2^indexWidth u : ℝ) * row u v (Fin.castLE (room u) i) := by
  rw [row_sum]
  obtain ⟨z,rfl⟩ := choose_surjective i l
  exact Finset.single_le_sum (f := fun z => v i (choose i z))
    (fun _ _ => nonneg _ _) (Finset.mem_univ z)

/-- For any fixed count, recover the sum of its coordinate scores at a
cost of one padded range factor for each independent tape. -/
theorem bound (l : ℕ) (le : l ≤ u) :
    (∑ i : Fin l, v (Fin.castLE le i) ⟨l,i.isLt,le⟩) ≤ (2^indexWidth u : ℝ)^2 * mean u v := by
  rw [pow_two,mul_assoc,mean_sum,Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (Fin.castLE (le.trans (room u)))
    (Fin.castLE_injective _).injOn (Finset.subset_univ _) ?_ ?_
  · intro i _
    exact row_bound u v nonneg (Fin.castLE le i) ⟨l,i.isLt,le⟩
  · intro j _ _
    exact mul_nonneg (by positivity) (row_nonneg u v nonneg j)

theorem bound_nat (l : ℕ) (le : l ≤ u) :
    (∑ i : Fin l, v (Fin.castLE le i) ⟨l,i.isLt,le⟩) ≤
      ((2^indexWidth u : ℕ) : ℝ)^2 * mean u v := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact bound u v nonneg l le
end
end OwfCommit.LengthAverage
