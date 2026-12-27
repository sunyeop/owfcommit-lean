import Mathlib.Probability.Distributions.Uniform

/-!
# Coverage at a uniformly sampled position

Each path has at most as many first occurrences inside its candidate set as there are
candidates. Averaging over a uniform position bounds the mass of first occurrences by the
weighted set size divided by the trial count plus the mass of successes outside the set.
-/
namespace OwfCommit.RecordingCoverage

noncomputable section

variable {α Ω : Type*} {W : ℕ}

/-- The trial succeeds and its value has not appeared at an earlier iteration. -/
def Fresh (trial : Fin W → Option α) (j : Fin W) : Prop :=
  trial j ≠ none ∧ ∀ i < j, trial i ≠ trial j

/-- Only accepted values outside the fixed candidate set count as outside. -/
def Outside (S : Finset α) (trial : Fin W → Option α) (j : Fin W) : Prop :=
  ∃ a, trial j = some a ∧ a ∉ S

def positions (event : Fin W → Prop) : Finset (Fin W) := by
  classical exact Finset.univ.filter event

@[simp] theorem mem_positions {event : Fin W → Prop} {j : Fin W} :
    j ∈ positions event ↔ event j := by
  classical simp [positions]

/-- All first successes inside S have different values. Every remaining first
success is an outside trial. The path may contain failures and repetitions. -/
theorem pathwise_distinct_count (S : Finset α) (trial : Fin W → Option α) :
    (positions (Fresh trial)).card ≤ S.card + (positions (Outside S trial)).card := by
  classical
  let inside := (positions (Fresh trial)).filter (fun j => trial j ∈ S.image some)
  have hin : inside.card ≤ S.card := by
    refine (Finset.card_le_card_of_injOn (t := S.image some) trial ?_ ?_).trans
      Finset.card_image_le
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j hj k hk hvalue
      have hfj := mem_positions.mp (Finset.mem_filter.mp hj).1
      have hfk := mem_positions.mp (Finset.mem_filter.mp hk).1
      rcases lt_trichotomy j k with h | h | h
      · exact (hfk.2 j h hvalue).elim
      · exact h
      · exact (hfj.2 k h hvalue.symm).elim
  have hcover : positions (Fresh trial) ⊆ inside ∪ positions (Outside S trial) := by
    intro j hj
    by_cases hinS : trial j ∈ S.image some
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hinS⟩)
    · apply Finset.mem_union_right _ ∘ mem_positions.mpr
      cases hv : trial j with
      | none => exact ((mem_positions.mp hj).1 hv).elim
      | some a =>
        exact ⟨a, hv, fun ha => hinS (Finset.mem_image.mpr ⟨a, ha, hv.symm⟩)⟩
  exact ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_right hin _)

/-- Joint event mass for the path weights and an independent uniform position.
The path weights may sum to less than one when a protocol aborts. -/
def uniformStopMass [Fintype Ω] (p : Ω → ℝ) (event : Ω → Fin W → Prop) : ℝ := by
  classical exact (∑ j : Fin W, ∑ ω, if event ω j then p ω else 0) / (W : ℝ)

theorem uniformStopMass_eq_weighted_count [Fintype Ω] (p : Ω → ℝ)
    (event : Ω → Fin W → Prop) :
    uniformStopMass p event = (∑ ω, p ω * (positions (event ω)).card) / (W : ℝ) := by
  classical
  unfold uniformStopMass
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_filter]
  simp [positions, nsmul_eq_mul, mul_comm]

/-- The root-recording coverage bound in Section 7. The candidate set may
depend on the path but is held fixed across that path's iterations. -/
theorem uniform_stop_fresh_le [Fintype Ω] (p : Ω → ℝ) (S : Ω → Finset α)
    (trial : Ω → Fin W → Option α) {B μ : ℝ}
    (hW : 0 < W) (hp : ∀ ω, 0 ≤ p ω)
    (hB : ∑ ω, p ω * (S ω).card ≤ B)
    (hout : uniformStopMass p (fun ω => Outside (S ω) (trial ω)) ≤ μ) :
    uniformStopMass p (fun ω => Fresh (trial ω)) ≤ B / (W : ℝ) + μ := by
  have hcount :
      (∑ ω, p ω * (positions (Fresh (trial ω))).card) ≤
      (∑ ω, p ω * (S ω).card) + ∑ ω, p ω * (positions (Outside (S ω) (trial ω))).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp ω)
    exact_mod_cast pathwise_distinct_count (S ω) (trial ω)
  have hW' : 0 ≤ (W : ℝ) := by exact_mod_cast hW.le
  rw [uniformStopMass_eq_weighted_count] at hout ⊢
  have h := div_le_div_of_nonneg_right hcount hW'
  rw [add_div] at h
  exact h.trans (add_le_add (div_le_div_of_nonneg_right hB hW') hout)

end

end OwfCommit.RecordingCoverage
