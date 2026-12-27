import OwfCommit.Trees.SubtreeTupleLaw
import OwfCommit.Recording.InternalCandidateCount

/-! Numerical budgets for the next native parent after its child job blocks,
allowing all child, parent and mask aborts to keep their original weights. -/
namespace OwfCommit.ParentBudget

open NativeTape.Reader NativeSenderOpening PrivateStopping SubtreeTupleLaw CausalIH ParentLabels
open scoped Classical ENNReal
noncomputable section

private theorem affine_expect {X : Type} (μ : PMF X) (a b : ℝ≥0∞) (f : X → ℝ≥0∞) :
    expect μ (fun x => a + b * f x) = a + b * expect μ f := by
  unfold expect
  simp_rw [mul_add,mul_left_comm (μ _) b]
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,μ.tsum_coe,one_mul]

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

/-- The child estimates refer to their own chronological start states.
The parent estimate can depend on the complete resulting row and lists. -/
theorem parent {m : ℕ} (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (v : ℕ) (hv : v ≤ m) (k j : ℕ) (p : Option (Row D))
    (conditional : Conditional D R n jobs observe (fun _ => 32) j p)
    (rate : ℝ≥0∞) (score : Option (Row D × (Fin m → Finset Message)) → ℝ≥0∞)
    (abort : score none = 0)
    (oneNode : ∀ r lists, some (r,lists) ∈ (record D R n jobs observe j p).support →
      score (some (r,lists)) ≤
      24 + rate * ((thresholdTuples (fun _ => k) v lists).card : ℝ≥0∞)) :
    expect (record D R n jobs observe j p) score ≤ 24 +
      rate * ((m.choose v : ℝ≥0∞) * ((32 : ℝ≥0∞)^(m-v) * (2 : ℝ≥0∞)^(v*k))) := by
  let μ := record D R n jobs observe j p
  let count (x : Option (Row D × (Fin m → Finset Message))) : ℝ≥0∞ :=
    x.elim 0 (fun y => ((thresholdTuples (fun _ => k) v y.2).card : ℝ≥0∞))
  have point : expect μ score ≤ expect μ (fun x => 24 + rate * count x) := by
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases reached : x ∈ μ.support
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      cases x with
      | none => rw [abort]; exact bot_le
      | some y => exact oneNode y.1 y.2 reached
    · have zero : μ x = 0 := not_ne_iff.mp reached
      simp [zero]
  exact point.trans ((affine_expect μ 24 rate count) ▸
    add_le_add_right (mul_le_mul_of_nonneg_left (record_threshold_uniform_le D R n jobs observe v hv k j p conditional) (by positivity : 0 ≤ rate)) _)

theorem internal_ceiling {k v : ℕ} (width : 37 ≤ k) (free : v ≤ 6) :
    24 + ((2 : ℝ≥0∞)^(k-37+1) / 2^((v+1)*(k-1)-3)) *
      ((Nat.choose 7 v : ℝ≥0∞) * (32^(7-v) * 2^(v*k))) ≤ 32 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simpa using (show 24 + ((2 : ℝ)^(k-37+1) / 2^((v+1)*(k-1)-3)) *
      ((Nat.choose 7 v : ℝ) * (32^(7-v) * 2^(v*k))) ≤ 32 by
    linarith [InternalCandidateCount.capacity width free])

theorem root_ceiling_lt {arity width free : ℕ} (hn : 0 < arity) (hk : 1680 ≤ width) :
    24 + ((2 : ℝ≥0∞)^(arity+1) / 2^(free*width+arity*width/42)) *
      ((Nat.choose arity free : ℝ≥0∞) * (32^(arity-free) * 2^(free*width))) < 25 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  have h := CausalCandidateCount.RootExperiment.capacity_terms (free := free) hn hk
  have choose : (Nat.choose arity free : ℝ) ≤ (2 : ℝ)^arity := by
    exact_mod_cast Nat.choose_le_two_pow arity free
  have h' : ((2 : ℝ)^(arity+1) / 2^(free*width+arity*width/42)) *
      ((Nat.choose arity free : ℝ) * (32^(arity-free) * 2^(free*width))) < 1 := by
    apply lt_of_le_of_lt _ h
    gcongr
  simpa using (show 24 + ((2 : ℝ)^(arity+1) / 2^(free*width+arity*width/42)) *
      ((Nat.choose arity free : ℝ) * (32^(arity-free) * 2^(free*width))) < 25 by linarith)

theorem root_ceiling {arity width free : ℕ} (hn : 0 < arity) (hk : 1680 ≤ width) :
    24 + ((2 : ℝ≥0∞)^(arity+1) / 2^(free*width+arity*width/42)) *
      ((Nat.choose arity free : ℝ≥0∞) * (32^(arity-free) * 2^(free*width))) ≤ 25 :=
  (root_ceiling_lt hn hk).le

end
end OwfCommit.ParentBudget
