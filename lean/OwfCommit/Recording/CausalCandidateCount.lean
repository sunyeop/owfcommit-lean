import OwfCommit.Trees.ChildTuples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the root outputs before the receiver's challenge

The child candidate sets are functions of the history *before* interactive
hashing at the root. The public lookup and the mask may use its full
transcript. This order lets us apply the fixed-set IH inequality inside
each conditional distribution, and then average over histories.
-/

namespace OwfCommit.CausalCandidateCount

open ChildTuples

noncomputable section

/-- The native indices that the public transcript maps into a fixed label set. -/
def compatible {I L : Type*} [Fintype I] [DecidableEq L]
    (lookup : I → L) (labels : Finset L) : Finset I :=
  Finset.univ.filter fun z => lookup z ∈ labels

/-- The total weight of paths with a given pre-child history. -/
def prefixMass {Ω : Type*} [Fintype Ω] {k : ℕ} (p : Ω → ℝ) (before : Ω → Fin k)
    (h : Fin k) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => before x = h), p x

/-- Conditional path weights for the child subtree. Division at an empty
history gives zero; the induction only queries children at positive mass. -/
def atPrefix {Ω : Type*} [Fintype Ω] {k : ℕ} (p : Ω → ℝ) (before : Ω → Fin k)
    (h : Fin k) (x : Ω) : ℝ :=
  if before x = h then p x / prefixMass p before h else 0

theorem atPrefix_nonneg {Ω : Type*} [Fintype Ω] {k : ℕ} {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (before : Ω → Fin k) (h : Fin k) (x : Ω) :
    0 ≤ atPrefix p before h x := by
  have hs : 0 ≤ prefixMass p before h := Finset.sum_nonneg fun y _ => hp y
  unfold atPrefix
  split
  · exact div_nonneg (hp x) hs
  · rfl

theorem atPrefix_total {Ω : Type*} [Fintype Ω] {k : ℕ} (p : Ω → ℝ)
    (before : Ω → Fin k) (h : Fin k) (hpos : 0 < prefixMass p before h) :
    ∑ x, atPrefix p before h x = 1 := by
  simp only [atPrefix, ← Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Convert a subtree bound at each nonempty history into the unnormalized
conditional means needed to iterate along the parent's children. -/
def sequentialChildren_of_subtrees {Ω A : Type*} [Fintype Ω] {m k : ℕ}
    (p : Ω → ℝ) (child : Ω → Fin m → Finset A) (hp : ∀ x, 0 ≤ p x)
    (before : Fin m → Ω → Fin k)
    (past : ∀ i j, j < i → ∀ x y, before i x = before i y →
      (child x j).card = (child y j).card)
    (children : ∀ i h, 0 < prefixMass p (before i) h →
      (∑ x, atPrefix p (before i) h x * (child x i).card) ≤ 32) :
    SequentialChildren p child := by
  refine ⟨k, before, past, ?_⟩
  intro i h
  let fibre := Finset.univ.filter fun x => before i x = h
  let total := prefixMass p (before i) h
  change (∑ x ∈ fibre, p x * (child x i).card) ≤ total * 32
  have ht : 0 ≤ total := Finset.sum_nonneg fun x _ => hp x
  rcases ht.eq_or_lt with hzero | hpos
  · have hz : ∀ x ∈ fibre, p x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hp x).mp hzero.symm
    rw [← hzero, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul])
  · have heq : (∑ x, atPrefix p (before i) h x * (child x i).card) =
        (∑ x ∈ fibre, p x * (child x i).card) / total := by
      simp only [atPrefix, ite_mul, zero_mul, ← Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by dsimp [total]; ring
    have hc := children i h hpos
    rw [heq] at hc
    simpa only [mul_comm total] using (div_le_iff₀ hpos).mp hc

/-- A finite root execution with the fixed-set IH inequality. The raw
data specifies its transcripts, child sets, weights, and public mask.
Weights are the original path masses, even when some runs abort. -/
structure RootData {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (candidates : Ω → Finset (List Bool)) where
  histories : ℕ
  mass : Fin histories → ℝ
  mass_nonneg : ∀ h, 0 ≤ mass h
  total_mass : ∑ h, mass h ≤ 1
  continuation : Fin histories → Ω → ℝ
  continuation_nonneg : ∀ h ω, 0 ≤ continuation h ω
  continuation_mass : ∀ h, ∑ ω, continuation h ω ≤ 1
  marginal : ∀ ω, weight ω = ∑ h, mass h * continuation h ω
  arity : ℕ
  arity_pos : 0 < arity
  width : ℕ
  min_width : 1680 ≤ width
  free : ℕ
  free_le : free ≤ arity
  hashBits : ℕ
  /-- The first-phase hash length for δ = 1/14, with integer division. -/
  hash_length : hashBits = free * width + arity * width / 42
  seeds : ℕ
  seeds_pos : 0 < seeds
  hash : Fin seeds → (Fin arity → Fin (2^width)) → Fin (2^hashBits)
  child : Fin histories → Fin arity → Finset (Fin (2^width))
  lookup : Ω → Fin (2^arity) → Fin seeds × Fin (2^hashBits)
  mask : Ω → Fin (2^arity) ↪ List Bool
  /-- Completed runs use the masked compatible set; an aborted run may
  have an empty set. For the upper bound it suffices to have inclusion. -/
  represented : ∀ h ω, 0 < continuation h ω →
    candidates ω ⊆ (compatible (lookup ω) (labels hash (allowed (child h) free))).map (mask ω)
  /-- The HNORV bound 24 + twice the number of indices times label density.
  The label space has size seeds * 2^hashBits. -/
  ih : ∀ h (Γ : Finset (Fin seeds × Fin (2^hashBits))),
    (∑ ω, continuation h ω * (compatible (lookup ω) Γ).card)
      ≤ 24 + ((2 : ℝ)^(arity+1) / 2^hashBits) * (Γ.card / (seeds : ℝ))

/-- Each child's conditional estimate applies at the history just before
that child. It can be supplied by induction on the seven-child subtrees. -/
structure RootExperiment {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ)
    (candidates : Ω → Finset (List Bool)) extends RootData weight candidates where
  child_sequence : SequentialChildren mass child

/-- Count all choices of free coordinates after bounding the expected
product for each fixed choice, using the conditional child means. -/
theorem tupleMean_le {Ω : Type*} [Fintype Ω] {m width free : ℕ}
    {p : Ω → ℝ} {child : Ω → Fin m → Finset (Fin (2^width))}
    (hp : ∀ h, 0 ≤ p h) (hTotal : ∑ h, p h ≤ 1) (hFree : free ≤ m)
    (C : SequentialChildren p child) :
    (∑ h, p h * (allowed (child h) free).card) ≤
      (m.choose free : ℝ) * ((32 : ℝ)^(m-free) * 2^(free*width)) := by
  classical
  let choices := (Finset.univ : Finset (Fin m)).powersetCard free
  let size (h : Ω) (U : Finset (Fin m)) : ℕ :=
    ∏ i, if i ∈ U then Fintype.card (Fin (2^width)) else (child h i).card
  let b : ℝ := 32^(m-free) * 2^(free*width)
  calc
    _ ≤ ∑ h, p h * ∑ U ∈ choices, (size h U : ℝ) := by
      apply Finset.sum_le_sum
      intro h _
      apply mul_le_mul_of_nonneg_left _ (hp h)
      exact_mod_cast allowed_card_le (child h) hFree
    _ = ∑ U ∈ choices, ∑ h, p h * (size h U : ℝ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _U ∈ choices, b := Finset.sum_le_sum fun U hU =>
      C.product_bound hTotal U (Finset.mem_powersetCard.mp hU).2 width (Fintype.card_fin _)
    _ = _ := by simp [choices, b]

/-- A fixed tuple set is hashed over every seed. The output mask can
depend on the actual transcript, since it preserves cardinality pathwise. -/
theorem fixedLabelCount_le_of_subset {Ω X I A V : Type*} [Fintype Ω] [Fintype I]
    [DecidableEq V] {seeds : ℕ} (hs : 0 < seeds)
    (hash : Fin seeds → X → V) (tuples : Finset X)
    (lookup : Ω → I → Fin seeds × V) (mask : Ω → I ↪ A)
    (S : Ω → Finset A) (kernel : Ω → ℝ) (hk : ∀ ω, 0 ≤ kernel ω)
    {c : ℝ} (hc : 0 ≤ c)
    (represented : ∀ ω, 0 < kernel ω →
      S ω ⊆ (compatible (lookup ω) (labels hash tuples)).map (mask ω))
    (ih : ∀ Γ : Finset (Fin seeds × V),
      (∑ ω, kernel ω * (compatible (lookup ω) Γ).card) ≤ 24 + c * (Γ.card / (seeds : ℝ))) :
    (∑ ω, kernel ω * (S ω).card) ≤ 24 + c * tuples.card := by
  let Γ := labels hash tuples
  have hd : (Γ.card : ℝ) / seeds ≤ tuples.card := by
    apply (div_le_iff₀ (by exact_mod_cast hs : 0 < (seeds : ℝ))).mpr
    have hcard := labels_card_le hash tuples
    simpa only [Nat.cast_mul, Fintype.card_fin, mul_comm] using
      (show (Γ.card : ℝ) ≤ (Fintype.card (Fin seeds) * tuples.card : ℕ) by exact_mod_cast hcard)
  calc
    _ ≤ ∑ ω, kernel ω * (compatible (lookup ω) Γ).card := by
      apply Finset.sum_le_sum
      intro ω _
      rcases (hk ω).eq_or_lt with hz | hpos
      · simp [← hz]
      · apply mul_le_mul_of_nonneg_left _ hpos.le
        have hcard := Finset.card_le_card (represented ω hpos)
        rw [Finset.card_map] at hcard
        exact_mod_cast hcard
    _ ≤ _ := (ih Γ).trans (by gcongr)

/-- Equality of the complete masked output set is the common special case. -/
theorem fixedLabelCount_le {Ω X I A V : Type*} [Fintype Ω] [Fintype I]
    [DecidableEq V] {seeds : ℕ} (hs : 0 < seeds)
    (hash : Fin seeds → X → V) (tuples : Finset X)
    (lookup : Ω → I → Fin seeds × V) (mask : Ω → I ↪ A)
    (S : Ω → Finset A) (kernel : Ω → ℝ) (hk : ∀ ω, 0 ≤ kernel ω)
    {c : ℝ} (hc : 0 ≤ c)
    (represented : ∀ ω, 0 < kernel ω →
      S ω = (compatible (lookup ω) (labels hash tuples)).map (mask ω))
    (ih : ∀ Γ : Finset (Fin seeds × V),
      (∑ ω, kernel ω * (compatible (lookup ω) Γ).card) ≤ 24 + c * (Γ.card / (seeds : ℝ))) :
    (∑ ω, kernel ω * (S ω).card) ≤ 24 + c * tuples.card :=
  fixedLabelCount_le_of_subset hs hash tuples lookup mask S kernel hk hc
    (fun ω hω => (represented ω hω).subset) ih

/-- Average a local estimate over its pre-challenge histories. -/
theorem averageNodeCount_le {H Ω : Type*} [Fintype H] [Fintype Ω]
    {p : Ω → ℝ} {mass : H → ℝ} {kernel : H → Ω → ℝ} {size : Ω → ℝ} {t : H → ℝ}
    {c T : ℝ} (hp : ∀ h, 0 ≤ mass h) (hs : ∑ h, mass h ≤ 1) (hc : 0 ≤ c)
    (marginal : ∀ ω, p ω = ∑ h, mass h * kernel h ω)
    (localCount : ∀ h, (∑ ω, kernel h ω * size ω) ≤ 24 + c * t h)
    (ht : ∑ h, mass h * t h ≤ T) :
    (∑ ω, p ω * size ω) ≤ 24 + c * T := by
  calc
    _ = ∑ h, mass h * ∑ ω, kernel h ω * size ω := by
      simp only [marginal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ h, mass h * (24 + c * t h) :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (localCount h) (hp h)
    _ = (∑ h, mass h) * 24 + c * ∑ h, mass h * t h := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun h _ => by ring
    _ ≤ 1 * 24 + c * T := add_le_add (mul_le_mul_of_nonneg_right hs (by norm_num))
        (mul_le_mul_of_nonneg_left ht hc)
    _ = _ := by rw [one_mul]

namespace RootExperiment

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {S : Ω → Finset (List Bool)}

private theorem tuple_mean (E : RootExperiment p S) :
    (∑ h, E.mass h * (allowed (E.child h) E.free).card) ≤
      (2 : ℝ)^E.arity * ((32 : ℝ)^(E.arity-E.free) * 2^(E.free*E.width)) := by
  apply (tupleMean_le E.mass_nonneg E.total_mass E.free_le E.child_sequence).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow E.arity E.free

private theorem local_count (E : RootExperiment p S) (h : Fin E.histories) :
    (∑ ω, E.continuation h ω * (S ω).card) ≤
      24 + ((2 : ℝ)^(E.arity+1) / 2^E.hashBits) * (allowed (E.child h) E.free).card := by
  exact fixedLabelCount_le_of_subset E.seeds_pos E.hash _ E.lookup E.mask S (E.continuation h)
    (E.continuation_nonneg h) (by positivity) (E.represented h) (E.ih h)
theorem capacity_terms {arity width free : ℕ} (hn : 0 < arity) (hk : 1680 ≤ width) :
    ((2 : ℝ)^(arity+1) / 2^(free * width + arity * width / 42)) *
      (2^arity * ((32 : ℝ)^(arity-free) * 2^(free*width))) < 1 := by
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  let e := arity + 1 + arity + 5*(arity-free) + free*width
  calc
    _ = (2 : ℝ)^e := by
      dsimp [e]
      rw [show (32 : ℝ) = 2^5 by norm_num]
      simp only [pow_add, pow_mul]
      ring
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by
      dsimp [e]
      have hmul := Nat.mul_le_mul_left arity hk
      have hs : 7 * arity + 2 ≤ arity * width / 42 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 42)).mpr (by omega)
      omega)

private theorem root_capacity (E : RootExperiment p S) :
    ((2 : ℝ)^(E.arity+1) / 2^E.hashBits) *
      (2^E.arity * ((32 : ℝ)^(E.arity-E.free) * 2^(E.free*E.width))) < 1 := by
  rw [E.hash_length]
  exact capacity_terms E.arity_pos E.min_width

/-- The expected number of masked candidate strings is strictly below 25,
even when the mask is chosen from the full transcript. -/
theorem candidateMean_lt (E : RootExperiment p S) :
    (∑ ω, p ω * (S ω).card) < 25 := by
  exact (averageNodeCount_le E.mass_nonneg E.total_mass (by positivity) E.marginal
    E.local_count E.tuple_mean).trans_lt (by linarith only [E.root_capacity])

/-- The constant used in the recording budget. -/
theorem candidateMean (E : RootExperiment p S) : ∑ ω, p ω * (S ω).card ≤ 32 :=
  E.candidateMean_lt.le.trans (by norm_num)

end RootExperiment

/-- Sampling a variant, a copy, and its initial history can select different
tree thresholds and widths. Each selected root has its own fixed-set count. -/
structure RootMixture {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (candidates : Ω → Finset (List Bool)) where
  contexts : ℕ
  mass : Fin contexts → ℝ
  mass_nonneg : ∀ c, 0 ≤ mass c
  total_mass : ∑ c, mass c ≤ 1
  pathWeight : Fin contexts → Ω → ℝ
  root : ∀ c, RootExperiment (pathWeight c) candidates
  marginal : ∀ ω, weight ω = ∑ c, mass c * pathWeight c ω

theorem RootMixture.candidateMean {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    {S : Ω → Finset (List Bool)} (M : RootMixture p S) :
    (∑ ω, p ω * (S ω).card) ≤ 32 := by
  calc
    _ = ∑ c, M.mass c * ∑ ω, M.pathWeight c ω * (S ω).card := by
      simp only [M.marginal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ c, M.mass c * 32 :=
      Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (M.root c).candidateMean (M.mass_nonneg c)
    _ = (∑ c, M.mass c) * 32 := (Finset.sum_mul ..).symm
    _ ≤ _ := by linarith only [M.total_mass]

end
end OwfCommit.CausalCandidateCount
