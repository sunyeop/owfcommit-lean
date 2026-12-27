import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting the child tuples allowed at a parent

The sets at the children are fixed when the parent's interactive hashing
starts. A tuple may lie outside those sets at up to the public threshold
number of positions. Each seed contributes at most one label per tuple.
-/

namespace OwfCommit.ChildTuples

noncomputable section

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Child positions where the tuple does not use a candidate. -/
def outside (S : Fin m → Finset α) (x : Fin m → α) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i ∉ S i

/-- The tuples allowed by a parent with public threshold w. -/
def allowed (S : Fin m → Finset α) (w : ℕ) : Finset (Fin m → α) :=
  Finset.univ.filter fun x => (outside S x).card ≤ w

/-- All child coordinates except the designated unrestricted ones must
    come from the candidate set for that child. -/
def withUnrestricted (S : Fin m → Finset α) (U : Finset (Fin m)) :
    Finset (Fin m → α) :=
  Fintype.piFinset fun i => if i ∈ U then Finset.univ else S i

theorem mem_withUnrestricted {S : Fin m → Finset α} {U : Finset (Fin m)}
    {x : Fin m → α} : x ∈ withUnrestricted S U ↔ outside S x ⊆ U := by
  rw [withUnrestricted, Fintype.mem_piFinset]
  constructor
  · intro hx i hi
    by_contra hn
    have hs : x i ∈ S i := by simpa [hn] using hx i
    exact (Finset.mem_filter.mp hi).2 hs
  · intro hx i
    by_cases hi : i ∈ U
    · simp [hi]
    · simpa [hi] using (show x i ∈ S i from by
        by_contra hn
        exact hi (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)))

theorem allowed_eq_union (S : Fin m → Finset α) {w : ℕ} (hw : w ≤ m) :
    allowed S w = (Finset.univ.powersetCard w).biUnion (withUnrestricted S) := by
  ext x
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_powersetCard, mem_withUnrestricted]
  constructor
  · intro hx
    obtain ⟨U, hcover, hu, hsize⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ (outside S x)) hx (by simpa using hw)
    exact ⟨U, ⟨hu, hsize⟩, hcover⟩
  · rintro ⟨U, ⟨_, rfl⟩, hx⟩
    exact Finset.card_le_card hx

theorem allowed_card_le (S : Fin m → Finset α) {w : ℕ} (hw : w ≤ m) :
    (allowed S w).card ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
      ∏ i, if i ∈ U then Fintype.card α else (S i).card := by
  rw [allowed_eq_union S hw]
  refine Finset.card_biUnion_le.trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro U _
  rw [withUnrestricted, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [hi]

variable {Seed X Y : Type*} [Fintype Seed]

/-- The labels obtainable by hashing one of the allowed inputs, over every seed. -/
def labels (h : Seed → X → Y) (s : Finset X) : Finset (Seed × Y) := by
  classical exact (Finset.univ ×ˢ s).image fun p => (p.1, h p.1 p.2)

theorem labels_card_le (h : Seed → X → Y) (s : Finset X) :
    (labels h s).card ≤ Fintype.card Seed * s.card := by
  classical
  simpa [labels] using (Finset.card_image_le (f := fun p : Seed × X => (p.1, h p.1 p.2))
    (s := (Finset.univ : Finset Seed) ×ˢ s))

variable {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]

/-- Multiply a conditional first moment by a nonnegative quantity known
    before the next child starts, and sum over histories. The weights need
    not be normalized individually on any fiber. -/
private theorem multiply_conditional (mass previous next : Ω → ℝ) (historyAt : Ω → H)
    (bound : ℝ) (hprev : ∀ x, 0 ≤ previous x)
    (hknown : ∀ x y, historyAt x = historyAt y → previous x = previous y)
    (hcond : ∀ h, (∑ x ∈ Finset.univ.filter (fun x => historyAt x = h), mass x * next x)
      ≤ (∑ x ∈ Finset.univ.filter (fun x => historyAt x = h), mass x) * bound) :
    (∑ x, mass x * (previous x * next x)) ≤ (∑ x, mass x * previous x) * bound := by
  classical
  rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ historyAt (fun x => mass x * (previous x * next x)),
      ← Finset.sum_fiberwise Finset.univ historyAt (fun x => mass x * previous x * bound)]
  apply Finset.sum_le_sum
  intro h _
  by_cases existsPrefix : ∃ x, historyAt x = h
  · obtain ⟨x₀, hx₀⟩ := existsPrefix
    calc
      _ = previous x₀ * ∑ x ∈ Finset.univ.filter (fun x => historyAt x = h), mass x * next x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hknown x x₀ ((Finset.mem_filter.mp hx).2.trans hx₀.symm)]
        ac_rfl
      _ ≤ previous x₀ * ((∑ x ∈ Finset.univ.filter (fun x => historyAt x = h), mass x) * bound) :=
        mul_le_mul_of_nonneg_left (hcond h) (hprev x₀)
      _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hknown x x₀ ((Finset.mem_filter.mp hx).2.trans hx₀.symm)]
        ac_rfl
  · have hnone : Finset.univ.filter (fun x => historyAt x = h) = ∅ := by
      ext x
      simp [show historyAt x ≠ h from fun hx => existsPrefix ⟨x, hx⟩]
    simp [hnone]

private theorem conditional_product_le (mass : Ω → ℝ) (hsum : ∑ x, mass x ≤ 1)
    {n : ℕ} (value : Fin n → Ω → ℝ) (bound : Fin n → ℝ) (historyAt : Fin n → Ω → H)
    (hv : ∀ i x, 0 ≤ value i x) (hb : ∀ i, 0 ≤ bound i)
    (hknown : ∀ i j, j < i → ∀ x y, historyAt i x = historyAt i y → value j x = value j y)
    (hcond : ∀ i h, (∑ x ∈ Finset.univ.filter (fun x => historyAt i x = h), mass x * value i x)
      ≤ (∑ x ∈ Finset.univ.filter (fun x => historyAt i x = h), mass x) * bound i) :
    (∑ x, mass x * ∏ i, value i x) ≤ ∏ i, bound i := by
  induction n with
  | zero => simpa using hsum
  | succ k ih =>
    simp only [Fin.prod_univ_castSucc]
    let last := Fin.last k
    have smaller := ih (fun i x => value i.castSucc x) (fun i => bound i.castSucc)
      (fun i => historyAt i.castSucc) (fun i => hv i.castSucc) (fun i => hb i.castSucc)
      (fun i j hj => hknown i.castSucc j.castSucc hj) (fun i => hcond i.castSucc)
    refine (multiply_conditional mass (fun x => ∏ i : Fin k, value i.castSucc x)
      (value last) (historyAt last) (bound last) ?_ ?_ (hcond last)).trans
      (mul_le_mul_of_nonneg_right smaller (hb last))
    · intro x
      exact Finset.prod_nonneg fun i _ => hv i.castSucc x
    · intro x y hxy
      exact Finset.prod_congr rfl fun i _ =>
        hknown last i.castSucc (Fin.castSucc_lt_last i) x y hxy

/-- The history before child i determines all earlier candidate counts. The
    induction hypothesis for this child bounds its conditional expected count
    at every history, including histories of mass zero. -/
structure SequentialChildren (mass : Ω → ℝ) (child : Ω → Fin m → Finset α) where
  historyCount : ℕ
  before : Fin m → Ω → Fin historyCount
  past : ∀ i j, j < i → ∀ x y, before i x = before i y →
    (child x j).card = (child y j).card
  nextMean : ∀ i h,
    (∑ x ∈ Finset.univ.filter (fun x => before i x = h), mass x * (child x i).card)
    ≤ (∑ x ∈ Finset.univ.filter (fun x => before i x = h), mass x) * 32

omit [DecidableEq α] in
/-- For one fixed choice of unrestricted children, iterating the
    conditional bound gives the manuscript's product estimate. -/
theorem SequentialChildren.product_bound {mass : Ω → ℝ} {child : Ω → Fin m → Finset α}
    (C : SequentialChildren mass child) (hsum : ∑ x, mass x ≤ 1)
    (U : Finset (Fin m)) {w : ℕ} (hw : U.card = w) (width : ℕ)
    (halphabet : Fintype.card α = 2 ^ width) :
    (∑ x, mass x * ((∏ i : Fin m, if i ∈ U then Fintype.card α else (child x i).card : ℕ) : ℝ))
      ≤ (32 : ℝ) ^ (m-w) * 2 ^ (w*width) := by
  classical
  let value (i : Fin m) (x : Ω) : ℝ :=
    if i ∈ U then Fintype.card α else (child x i).card
  let bound (i : Fin m) : ℝ := if i ∈ U then Fintype.card α else 32
  have estimate := conditional_product_le mass hsum value bound C.before
    (fun i x => by dsimp [value]; split <;> exact Nat.cast_nonneg _)
    (fun i => by dsimp [bound]; split <;> exact Nat.cast_nonneg _)
    (fun i j hij x y hxy => by simp only [value, C.past i j hij x y hxy])
    (fun i h => by
      by_cases hi : i ∈ U
      · simp [value, bound, hi, Finset.sum_mul]
      · simpa [value, bound, hi] using C.nextMean i h)
  calc
    _ = ∑ x, mass x * ∏ i, value i x := by
      simp [value, Nat.cast_ite]
    _ ≤ ∏ i, bound i := estimate
    _ = _ := by
      simp only [bound, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.prod_const, halphabet, Nat.cast_pow, Nat.cast_ofNat, hw]
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
      simp [hw, ← pow_mul, mul_comm]

end

end OwfCommit.ChildTuples
