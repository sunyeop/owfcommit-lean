import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic

/-! Ordered products in the CHV branch calculation. A step at a later
time multiplies on the left. All identities are valid in a noncommutative
ring, including a ring of path-indexed endomorphisms. -/
namespace OwfCommit.ExtractionBoundIdentity

open Finset

variable {R : Type*} [Ring R]

/-- The time interval `[a,b)` in a branch, empty when `b ≤ a`. -/
def segment (A : ℕ → R) (a : ℕ) : ℕ → R
  | 0 => 1
  | b + 1 => if a ≤ b then A b * segment A a b else 1

@[simp] theorem segment_self (A : ℕ → R) (a : ℕ) : segment A a a = 1 := by
  cases a <;> simp [segment]

theorem segment_step (A : ℕ → R) {a b : ℕ} (hab : a ≤ b) :
    segment A a (b + 1) = A b * segment A a b := by
  simp only [segment, hab, ↓reduceIte]

theorem segment_split (A : ℕ → R) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segment A a c = segment A b c * segment A a b := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hbc ih =>
    rw [segment_step A (hab.trans hbc), segment_step A hbc, ih, mul_assoc]

/-- Replace one step at a time. At position `j`, only earlier steps
remain in the original product. -/
theorem telescope (L A E : ℕ → R) (n : ℕ)
    (step : ∀ j < n, L j = A j * (1 - E j)) :
    segment L 0 n = segment A 0 n -
      ∑ j ∈ range n, segment A j n * E j * segment L 0 j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have advance :
        (∑ j ∈ range n, segment A j (n+1) * E j * segment L 0 j) =
          A n * ∑ j ∈ range n, segment A j n * E j * segment L 0 j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [segment_step A (Nat.le_of_lt (mem_range.mp hj))]
      simp only [mul_assoc]
    rw [segment_step L (Nat.zero_le n), segment_step A (Nat.zero_le n),
      sum_range_succ, advance, segment_step A (Nat.le_refl n), segment_self, mul_one,
      step n (Nat.lt_succ_self n), mul_sub, mul_one, sub_mul,
      ← sub_sub, ← mul_sub, ← prev]

/-- Equation (21) of CHV. The double sum keeps the two error positions
strictly ordered and retains the original product below the earlier one. -/
theorem decomposition (L U V Eu Ev : ℕ → R) (n : ℕ)
    (hu : ∀ i < n, L i = U i * (1 - Eu i))
    (hv : ∀ j < n, L j = V j * (1 - Ev j)) :
    segment L 0 n = segment V 0 n -
      (∑ j ∈ range n, segment V j n * Ev j * segment U 0 j) +
      ∑ j ∈ range n, ∑ i ∈ range j,
        segment V j n * Ev j * segment U i j * Eu i * segment L 0 i := by
  rw [telescope L V Ev n hv]
  have expand :
      (∑ j ∈ range n, segment V j n * Ev j * segment L 0 j) =
        (∑ j ∈ range n, segment V j n * Ev j * segment U 0 j) -
        ∑ j ∈ range n, ∑ i ∈ range j,
          segment V j n * Ev j * segment U i j * Eu i * segment L 0 i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [telescope L U Eu j (fun i hi => hu i (hi.trans (mem_range.mp hj))),
      mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
  rw [expand]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]

/-- The triangle inequality after applying any additive observation.
An observation may apply the product to a fixed input, follow it with a
terminal map and collect all accepted branches in one Hilbert space. -/
theorem norm_decomposition {H : Type*} [SeminormedAddCommGroup H]
    (T : R →+ H) (L U V Eu Ev : ℕ → R) (n : ℕ)
    (hu : ∀ i < n, L i = U i * (1 - Eu i))
    (hv : ∀ j < n, L j = V j * (1 - Ev j)) :
    ‖T (segment L 0 n)‖ ≤ ‖T (segment V 0 n)‖ +
      (∑ j ∈ range n, ‖T (segment V j n * Ev j * segment U 0 j)‖) +
      ∑ j ∈ range n, ∑ i ∈ range j,
        ‖T (segment V j n * Ev j * segment U i j * Eu i * segment L 0 i)‖ := by
  rw [decomposition L U V Eu Ev n hu hv]
  simp only [map_add, map_sub, map_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact norm_sum_le _ _

end OwfCommit.ExtractionBoundIdentity
