import OwfCommit.Recording.CausalCandidateCount
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional candidate counts in a tree of commitments

The history before each child fixes the sizes of the earlier candidate sets. Induction gives
an expected count of at most 32 at each seven-child node. The root bound uses a separate hash
length and also holds after averaging over the public choices.
-/
namespace OwfCommit.InternalCandidateCount

open ChildTuples CausalCandidateCount

noncomputable section

/-- Seven children have output width k. With at most w unrestricted children
    the parent's hash uses (w+1)(k-1)-3 bits, and interactive hashing returns
    k-37 bits. These actual parameters leave at most 8 above the IH offset 24. -/
theorem capacity {k w : ℕ} (hk : 37 ≤ k) (hw : w ≤ 6) :
    ((2 : ℝ)^(k-37+1) / 2^((w+1)*(k-1)-3)) *
      ((Nat.choose 7 w : ℝ) * (32^(7-w) * 2^(w*k))) ≤ 8 := by
  have choices : Nat.choose 7 w ≤ 2^(4*w) := by
    interval_cases w <;> decide
  have hc : (Nat.choose 7 w : ℝ) ≤ (2 : ℝ)^(4*w) := by exact_mod_cast choices
  have hexp : (k-37+1) + (4*w) + (5*(7-w)) + (w*k) = ((w+1)*(k-1)-3) + 3 := by
    interval_cases w <;> omega
  calc
    _ ≤ ((2 : ℝ)^(k-37+1) / 2^((w+1)*(k-1)-3)) *
          ((2 : ℝ)^(4*w) * (32^(7-w) * 2^(w*k))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = 8 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      calc
        _ = (2 : ℝ)^((k-37+1) + (4*w) + (5*(7-w)) + (w*k)) := by
          rw [show (32 : ℝ) = 2^5 by norm_num]
          simp only [pow_add, pow_mul]
          ring
        _ = _ := by rw [hexp, pow_add]; ring

/-- A seven-child node of Lemma 5.6, after any fixed history at the start of
    its subtree. The child lists depend only on histories before this node's
    challenges. The candidate output and lookup use the completed transcript. -/
structure Experiment {Ω : Type*} [Fintype Ω] (k w : ℕ) (p : Ω → ℝ)
    (out : Ω → Finset (Fin (2^(k-37)))) where
  histories : ℕ
  mass : Fin histories → ℝ
  mass_nonneg : ∀ h, 0 ≤ mass h
  total_mass : ∑ h, mass h ≤ 1
  kernel : Fin histories → Ω → ℝ
  kernel_nonneg : ∀ h ω, 0 ≤ kernel h ω
  marginal : ∀ ω, p ω = ∑ h, mass h * kernel h ω
  seeds : ℕ
  seeds_pos : 0 < seeds
  hash : Fin seeds → (Fin 7 → Fin (2^k)) → Fin (2^((w+1)*(k-1)-3))
  child : Fin histories → Fin 7 → Finset (Fin (2^k))
  lookup : Ω → Fin (2^(k-37)) → Fin seeds × Fin (2^((w+1)*(k-1)-3))
  /-- Aborted paths may report the empty set. On every continuation of positive
      mass, each reported output must satisfy the parent's lookup equation. -/
  represented : ∀ h ω, 0 < kernel h ω →
    out ω ⊆ compatible (lookup ω) (labels hash (allowed (child h) w))
  ih : ∀ h (Γ : Finset (Fin seeds × Fin (2^((w+1)*(k-1)-3)))),
    (∑ ω, kernel h ω * (compatible (lookup ω) Γ).card)
      ≤ 24 + ((2 : ℝ)^(k-37+1) / 2^((w+1)*(k-1)-3)) * (Γ.card / (seeds : ℝ))

/-- The induction step has the same bound as its conditional child hypotheses.
    It applies after any starting transcript and allows subprobability masses. -/
theorem Experiment.expectedCount_le {Ω : Type*} [Fintype Ω] {k w : ℕ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^(k-37)))} (E : Experiment k w p out)
    (hk : 37 ≤ k) (hw : w ≤ 6) (sequence : SequentialChildren E.mass E.child) :
    (∑ ω, p ω * (out ω).card) ≤ 32 := by
  let c := (2 : ℝ)^(k-37+1) / 2^((w+1)*(k-1)-3)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlocal (h : Fin E.histories) :
      (∑ ω, E.kernel h ω * (out ω).card) ≤ 24 + c * (allowed (E.child h) w).card := by
    apply fixedLabelCount_le_of_subset E.seeds_pos E.hash (allowed (E.child h) w) E.lookup
      (fun _ => Function.Embedding.refl _) out (E.kernel h) (E.kernel_nonneg h) hc
    · intro ω hp
      simpa using E.represented h ω hp
    · exact E.ih h
  have ht := tupleMean_le E.mass_nonneg E.total_mass (by omega : w ≤ 7) sequence
  have h := averageNodeCount_le E.mass_nonneg E.total_mass hc E.marginal hlocal ht
  exact h.trans ((add_le_add le_rfl (capacity hk hw)).trans_eq (by norm_num))

/-- The history immediately before each child determines the sizes of the
    lists at earlier children. It may contain other classical protocol data. -/
structure ChildOrder {Ω A : Type*} {m : ℕ} (child : Ω → Fin m → Finset A) where
  histories : ℕ
  before : Fin m → Ω → Fin histories
  past : ∀ i j, j < i → ∀ x y, before i x = before i y →
    (child x j).card = (child y j).card

/-- The base case consists of the frozen source indices. A positive-depth
    node supplies the raw IH experiment and the seven subtrees on the
    conditional path laws at each nonempty prefix. -/
def TreeAt : ℕ → {Ω : Type} → [Fintype Ω] → (k : ℕ) →
    (Ω → ℝ) → (Ω → Finset (Fin (2^k))) → Prop
  | 0, _, _, _, p, out => ∀ ω, 0 < p ω → (out ω).card ≤ 2
  | depth+1, _, _, k, p, out =>
    ∃ (w : Fin 7) (E : Experiment (k+37) w.val p out) (O : ChildOrder E.child),
      ∀ i h, 0 < prefixMass E.mass (O.before i) h →
        TreeAt depth (k+37) (atPrefix E.mass (O.before i) h) (fun x => E.child x i)

/-- Induction on the remaining depth gives a conditional mean bound after
    every starting history; the induction hypothesis is used only at nonempty
    histories before a child. No internal-node mean is an assumption. -/
theorem TreeAt.mean_le {depth : ℕ} {Ω : Type} [Fintype Ω] {k : ℕ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^k))}
    (tree : TreeAt depth k p out) (hp : ∀ x, 0 ≤ p x) (htotal : ∑ x, p x ≤ 1) :
    (∑ x, p x * (out x).card) ≤ 32 := by
  induction depth generalizing Ω k with
  | zero =>
    have hlocal (x : Ω) : p x * (out x).card ≤ p x * 2 := by
      rcases (hp x).eq_or_lt with hz | hpos
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast tree x hpos) (hp x)
    calc
      _ ≤ ∑ x, p x * 2 := Finset.sum_le_sum fun x _ => hlocal x
      _ = (∑ x, p x) * 2 := (Finset.sum_mul ..).symm
      _ ≤ 32 := by linarith only [htotal]
  | succ d ind =>
    obtain ⟨w, E, O, below⟩ := tree
    apply E.expectedCount_le (by omega) (by have := w.isLt; omega)
    apply sequentialChildren_of_subtrees E.mass E.child E.mass_nonneg O.before O.past
    intro i h hpos
    exact ind (below i h hpos) (atPrefix_nonneg E.mass_nonneg _ h) (atPrefix_total _ _ h hpos).le

/-- The top node has the manuscript's separate arity and hash length. Its
    children start the seven-child induction, at the width fixed by the root. -/
structure TreeRootExperiment {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (S : Ω → Finset (List Bool)) where
  root : RootData p S
  order : ChildOrder root.child
  depth : ℕ
  children : ∀ i h, 0 < prefixMass root.mass (order.before i) h →
    TreeAt depth root.width (atPrefix root.mass (order.before i) h) (fun x => root.child x i)

def TreeRootExperiment.toRootExperiment {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} {S : Ω → Finset (List Bool)} (E : TreeRootExperiment p S) :
    RootExperiment p S where
  toRootData := E.root
  child_sequence := sequentialChildren_of_subtrees E.root.mass E.root.child
    E.root.mass_nonneg E.order.before E.order.past fun i h hpos =>
      (TreeAt.mean_le (E.children i h hpos)
        (atPrefix_nonneg E.root.mass_nonneg _ h) (atPrefix_total _ _ h hpos).le)

/-- Each public variant supplies its own recursive tree and may have a
    different width, threshold sequence, or subprobability path law. -/
structure TreeRootMixture {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (candidates : Ω → Finset (List Bool)) where
  contexts : ℕ
  mass : Fin contexts → ℝ
  mass_nonneg : ∀ c, 0 ≤ mass c
  total_mass : ∑ c, mass c ≤ 1
  pathWeight : Fin contexts → Ω → ℝ
  tree : ∀ c, TreeRootExperiment (pathWeight c) candidates
  marginal : ∀ ω, weight ω = ∑ c, mass c * pathWeight c ω

/-- The bound used in the root recording budget, now starting from the
    source cardinalities in each tree and averaging across the public grid. -/
theorem TreeRootMixture.candidateMean {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} {S : Ω → Finset (List Bool)} (M : TreeRootMixture p S) :
    (∑ ω, p ω * (S ω).card) ≤ 32 := by
  let mixed : RootMixture p S :=
    { contexts := M.contexts, mass := M.mass, mass_nonneg := M.mass_nonneg,
      total_mass := M.total_mass, pathWeight := M.pathWeight,
      root := fun c => (M.tree c).toRootExperiment, marginal := M.marginal }
  exact mixed.candidateMean

end

end OwfCommit.InternalCandidateCount
