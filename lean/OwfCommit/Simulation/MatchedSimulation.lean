import OwfCommit.Model.ClassicalMessageTheorem

/-!
# Hiding in the matched simulation branch

Switching one matrix entry changes the score of a continuation by at most the hiding error
for that bit. Summing these changes bounds the bias after accounting for the simulator's fair
guess.
-/
namespace OwfCommit.MatchedSimulation

open ClassicalInteraction Filter
open scoped ENNReal

noncomputable section

/-- A continuation of a switched commitment has a common acceptance
    probability on each conditional receiver state and public transcript. -/
structure Continuation (P : BitProtocol) (n : ℕ) where
  receiver : QuantumReceiver
  score : Label P n receiver → ℝ
  range : ∀ u, score u ∈ Set.Icc (0 : ℝ) 1

def Continuation.mean {P n} (C : Continuation P n) (b : Bool) : ℝ :=
  ∑ u, probability P C.receiver n b u * C.score u

theorem Continuation.bias_le {P n} (C : Continuation P n) :
    ENNReal.ofReal |C.mean false - C.mean true| ≤ (views P n C.receiver).traceDistance := by
  let d (u : Label P n C.receiver) := probability P C.receiver n false u -
    probability P C.receiver n true u
  have hz : ∑ u, d u = 0 := by simp only [d, Finset.sum_sub_distrib, sum_probability, sub_self]
  have he : 2 * (C.mean false - C.mean true) = ∑ u, d u * (2 * C.score u - 1) := by
    unfold Continuation.mean
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      _ = ∑ u, d u * (2 * C.score u - 1) + ∑ u, d u := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        dsimp only [d]
        ring
      _ = _ := by rw [hz, add_zero]
  have hpoint (u : Label P n C.receiver) : |d u * (2 * C.score u - 1)| ≤ |d u| := by
    rw [abs_mul]
    have hc : |2 * C.score u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(C.range u).1],
      by linarith [(C.range u).2]⟩
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans_eq (mul_one _)
  rw [traceDistance_views]
  apply ENNReal.ofReal_le_ofReal
  have h : |2 * (C.mean false - C.mean true)| ≤ ∑ u, |d u| := by
    rw [he]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => hpoint u)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using h)

/-- Hybrid 0 uses the genuine relabeled graph. Hybrid m uses the cycle
    matrix. The score can test a match or an arbitrary final measurement
    after opening the cycle. The same on-cycle tapes may be retained. -/
structure MatrixHybrids (P : BitProtocol) (n m : ℕ) (real simulated : ℝ) where
  value : ℕ → ℝ
  first : value 0 = real
  last : value m = simulated
  switch : ∀ i < m, ∃ C : Continuation P n,
    |value (i+1) - value i| ≤ |C.mean false - C.mean true|

private theorem abs_chain_le (v : ℕ → ℝ) (m : ℕ) :
    |v m - v 0| ≤ ∑ i ∈ Finset.range m, |v (i+1) - v i| := by
  induction m with
  | zero => simp
  | succ i hi =>
    rw [Finset.sum_range_succ]
    have h := abs_add_le (v i - v 0) (v (i+1) - v i)
    rw [show v i - v 0 + (v (i+1) - v i) = v (i+1) - v 0 by ring] at h
    exact h.trans (add_le_add hi le_rfl)

theorem MatrixHybrids.bias_le {P n m real simulated} (H : MatrixHybrids P n m real simulated)
    {ε : ℝ≥0∞} (hide : ∀ R, (views P n R).traceDistance ≤ ε) :
    ENNReal.ofReal |simulated - real| ≤ (m : ℝ≥0∞) * ε := by
  have chain := abs_chain_le H.value m
  rw [H.first, H.last] at chain
  refine (ENNReal.ofReal_le_ofReal chain).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  calc
    _ ≤ ∑ _i ∈ Finset.range m, ε := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨C,h⟩ := H.switch i (Finset.mem_range.mp hi)
      exact (ENNReal.ofReal_le_ofReal h).trans (C.bias_le.trans (hide C.receiver))
    _ = _ := by simp [nsmul_eq_mul]

/-- The guess is a fair independent bit. On a match, a tested honest
    output has mass z on challenge zero and r on challenge one. Only the
    cycle-opening challenge is changed by the simulator. The test that
    always accepts yields the match-probability estimate as a special case. -/
theorem doubled_matched_bias {P n m r s} (H : MatrixHybrids P n m r s)
    {ε : ℝ≥0∞} (hide : ∀ R, (views P n R).traceDistance ≤ ε) (z : ℝ) :
    ENNReal.ofReal |2 * ((z+s)/2) - (z+r)| ≤ (m : ℝ≥0∞) * ε := by
  rw [show 2 * ((z+s)/2) - (z+r) = s-r by ring]
  exact H.bias_le hide

end
end OwfCommit.MatchedSimulation
