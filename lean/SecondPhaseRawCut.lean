import InternalCandidateCount
import LeafOpeningCoverage
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort

/-!
# The second-phase full-support estimate

For each fixed bad first opening the unrestricted child positions are fixed before any fresh
second-phase challenges. The external IH estimates apply to the actual continuation kernel with
its target sets fixed before the local IH challenge. The root argument averages them over the
pre-IH histories and the uniformly chosen trial slot.
-/

namespace OwfCommit.SecondPhaseRawCut

open CausalCandidateCount ChildTuples RecordingCoverage
open scoped Classical

noncomputable section

/-- Select the first `v+1` bad positions in the public child order. -/
def firstBad {m : ℕ} (bad : Finset (Fin m)) (v : ℕ) : Finset (Fin m) :=
  (bad.sort.take (v+1)).toFinset

theorem firstBad_subset {m v : ℕ} (bad : Finset (Fin m)) : firstBad bad v ⊆ bad := by
  intro i hi
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))

theorem firstBad_card {m v : ℕ} {bad : Finset (Fin m)} (hbad : v+1 ≤ bad.card) :
    (firstBad bad v).card = v+1 := by
  rw [firstBad, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (bad.sort_nodup _)),
    List.length_take, Finset.length_sort, min_eq_left hbad]

def badPositions {m : ℕ} {ι : Type} (child : Fin m → ThresholdTree ι) (heavy : Finset ι) :
    Finset (Fin m) := Finset.univ.filter fun i => ¬ (child i).covers heavy

/-- A failing heavy cut has enough bad children. In particular the case `v = m`
    cannot give a bad root. -/
theorem bad_card_of_not_covers {m v : ℕ} {ι : Type} (child : Fin m → ThresholdTree ι)
    (heavy : Finset ι) (h : ¬ (ThresholdTree.node m v child).covers heavy) :
    v+1 ≤ (badPositions child heavy).card := by
  classical
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => (child i).covers heavy)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  simp only [ThresholdTree.covers] at h
  unfold badPositions
  omega

theorem free_card {m v : ℕ} {bad : Finset (Fin m)} (hbad : v+1 ≤ bad.card) :
    ((Finset.univ : Finset (Fin m)) \ firstBad bad v).card = m-v-1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    firstBad_card hbad, Nat.sub_sub]

/-- A publicly verified lookup is compatible whenever its witness lies in the fixed source set. -/
theorem compatible_of_witness {I Seed X Y : Type} [Fintype I] [Fintype Seed]
    (lookup : I → Seed × Y) (hash : Seed → X → Y)
    (source : Finset X) {z : I} {x : X} (hx : x ∈ source)
    (verify : (lookup z).2 = hash (lookup z).1 x) :
    z ∈ compatible lookup (labels hash source) := by
  classical
  unfold compatible labels
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
  exact ⟨((lookup z).1,x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩,
    Prod.ext rfl verify.symm⟩

/-- At a bad parent only the witnesses in the first `v+1` selected children need to be
    in their full-support child sets. Public verification then supplies the label inclusion. -/
theorem compatible_of_selected_children {I Seed X Y : Type} [Fintype I] [Fintype Seed]
    [Fintype X] [DecidableEq X] {m v : ℕ}
    (lookup : I → Seed × Y) (hash : Seed → (Fin m → X) → Y)
    (child : Fin m → Finset X) (bad : Finset (Fin m)) {z : I} {x : Fin m → X}
    (hx : ∀ i ∈ firstBad bad v, x i ∈ child i)
    (verify : (lookup z).2 = hash (lookup z).1 x) :
    z ∈ compatible lookup (labels hash (withUnrestricted child (Finset.univ \ firstBad bad v))) := by
  refine compatible_of_witness lookup hash _ ?_ verify
  rw [mem_withUnrestricted]
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbad => (Finset.mem_filter.mp hi).2 (hx i hbad)⟩

/-- At a light source with zero hash width, the fiber is empty. The integer cardinal
    premise also handles a negative light-threshold exponent by truncation to zero. -/
theorem light_fiber_empty {X : Type} {fiber : Finset X} {n t δ k : ℕ}
    (light : fiber.card < 2^(n-t-(δ+k+2))) (zeroWidth : n-t-δ = 0) : fiber = ∅ := by
  have hexp : n-t-(δ+k+2) = 0 := by omega
  apply Finset.card_eq_zero.mp
  rw [hexp, pow_zero] at light
  omega

private theorem light_numeric {n t δ k c : ℕ} (light : c < 2^(n-t-(δ+k+2))) :
    ((2 : ℝ)^(k+1) / 2^(n-t-δ)) * c ≤ 1/2 := by
  by_cases hzero : n-t ≤ δ+k+2
  · have hexp : n-t-(δ+k+2) = 0 := by omega
    rw [hexp, pow_zero] at light
    have hc : c = 0 := by omega
    simp [hc]
  · have hexp : n-t-δ = (n-t-(δ+k+2)) + (k+2) := by omega
    have hc : (c : ℝ) ≤ (2 : ℝ)^(n-t-(δ+k+2)) := by exact_mod_cast light.le
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
    rw [hexp, pow_add (2 : ℝ) (n-t-(δ+k+2)) (k+2), pow_succ (2 : ℝ) (k+1)]
    field_simp

/-- Full-support mean at a light leaf, from its fixed-set IH first-moment estimate. -/
theorem light_leaf_count {Ω X : Type} [Fintype Ω] {n t δ k seeds : ℕ}
    (fiber : Finset X) (light : fiber.card < 2^(n-t-(δ+k+2))) (hs : 0 < seeds)
    (hash : Fin seeds → X → Fin (2^(n-t-δ)))
    (lookup : Ω → Fin (2^k) → Fin seeds × Fin (2^(n-t-δ)))
    (out : Ω → Finset (Fin (2^k))) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (represented : ∀ ω, 0 < p ω → out ω ⊆ compatible (lookup ω) (labels hash fiber))
    (ih : ∀ Γ : Finset (Fin seeds × Fin (2^(n-t-δ))),
      (∑ ω, p ω * (compatible (lookup ω) Γ).card) ≤
        24 + ((2 : ℝ)^(k+1) / 2^(n-t-δ)) * (Γ.card / (seeds : ℝ))) :
    (∑ ω, p ω * (out ω).card) ≤ 32 := by
  have h := fixedLabelCount_le_of_subset hs hash fiber lookup (fun _ => Function.Embedding.refl _)
    out p hp (by positivity : 0 ≤ (2 : ℝ)^(k+1) / 2^(n-t-δ))
    (fun ω hw => by simpa using represented ω hw) ih
  linarith only [h, light_numeric light]

/-- A source with zero hash width and a valid light first opening has no second-phase label. -/
theorem light_leaf_zero_width {X : Type} {n t δ k seeds : ℕ} {fiber : Finset X}
    (light : fiber.card < 2^(n-t-(δ+k+2))) (hz : n-t-δ = 0)
    (hash : Fin seeds → X → Fin (2^(n-t-δ))) : labels hash fiber = ∅ := by
  rw [light_fiber_empty light hz]
  simp [labels]

def density {seeds a : ℕ} (S : Finset (Fin seeds × Fin (2^a))) : ℝ :=
  (S.card : ℝ) / ((seeds : ℝ) * 2^a)

private theorem density_nonneg {seeds a : ℕ} (S : Finset (Fin seeds × Fin (2^a))) :
    0 ≤ density S := by unfold density; positivity

/-- Average label density for one fixed unrestricted set. This is the second-phase
    `J=1` estimate, using the same conditional child bounds as the first phase. -/
theorem fixed_density_le {H : Type} [Fintype H] {m k w a seeds : ℕ}
    (mass : H → ℝ) (hp : ∀ h, 0 ≤ mass h) (ht : ∑ h, mass h ≤ 1)
    (child : H → Fin m → Finset (Fin (2^k))) (sequence : SequentialChildren mass child)
    (U : Finset (Fin m)) (hw : U.card = w) (hs : 0 < seeds)
    (hash : Fin seeds → (Fin m → Fin (2^k)) → Fin (2^a)) :
    (∑ h, mass h * density (labels hash (withUnrestricted (child h) U))) ≤
      ((32 : ℝ)^(m-w) * 2^(w*k)) / 2^a := by
  have hs' : 0 < (seeds : ℝ) := by exact_mod_cast hs
  have hlocal (h : H) : density (labels hash (withUnrestricted (child h) U)) ≤
      ((withUnrestricted (child h) U).card : ℝ) / 2^a := by
    unfold density
    have hcard : (↑(labels hash (withUnrestricted (child h) U)).card : ℝ) ≤
        (seeds : ℝ) * (withUnrestricted (child h) U).card := by
      exact_mod_cast (labels_card_le hash (withUnrestricted (child h) U)).trans_eq (by rw [Fintype.card_fin])
    refine (div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_
    field_simp
  have hprod := sequence.product_bound ht U hw k (Fintype.card_fin _)
  have hcard (h : H) : (withUnrestricted (child h) U).card =
      ∏ i, if i ∈ U then Fintype.card (Fin (2^k)) else (child h i).card := by
    rw [withUnrestricted, Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp [hi]
  calc
    _ ≤ ∑ h, mass h * ((withUnrestricted (child h) U).card : ℝ) / 2^a := by
      simp_rw [mul_div_assoc]
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hlocal h) (hp h)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by simpa only [hcard] using hprod) (by positivity)

/-- Leaf data from the full public opening relation, before the fresh IH challenges. -/
structure LightLeafRun {Ω : Type} [Fintype Ω] (k : ℕ)
    (p : Ω → ℝ) (out : Ω → Finset (Fin (2^k))) where
  n : ℕ
  t : ℕ
  slack : ℕ
  fiber : Finset (Fin (2^n))
  light : fiber.card < 2^(n-t-(slack+k+2))
  seeds : ℕ
  seeds_pos : 0 < seeds
  hash : Fin seeds → Fin (2^n) → Fin (2^(n-t-slack))
  lookup : Ω → Fin (2^k) → Fin seeds × Fin (2^(n-t-slack))
  represented : ∀ ω, 0 < p ω → out ω ⊆ compatible (lookup ω) (labels hash fiber)
  ih : ∀ Γ : Finset (Fin seeds × Fin (2^(n-t-slack))),
    (∑ ω, p ω * (compatible (lookup ω) Γ).card) ≤
      24 + ((2 : ℝ)^(k+1) / 2^(n-t-slack)) * (Γ.card / (seeds : ℝ))

theorem LightLeafRun.empty_of_hashWidth_zero {Ω : Type} [Fintype Ω] {k : ℕ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^k))} (L : LightLeafRun k p out)
    (hz : L.n-L.t-L.slack = 0) {ω : Ω} (hω : 0 < p ω) : out ω = ∅ := by
  have h := L.represented ω hω
  rw [light_leaf_zero_width L.light hz L.hash] at h
  apply Finset.subset_empty.mp
  simpa [compatible] using h

/-- The parent estimate keeps a single pattern of restricted children fixed before IH.
    Entries for unrestricted children can be empty because their full alphabet is included
    by `withUnrestricted`. -/
structure FixedInternalRun {Ω : Type} [Fintype Ω] (k w : ℕ)
    (p : Ω → ℝ) (out : Ω → Finset (Fin (2^(k-37))))
    extends InternalCandidateCount.Experiment k w p out where
  free : Finset (Fin 7)
  free_card : free.card = w
  free_empty : ∀ h i, i ∈ free → child h i = ∅
  fixed : ∀ h ω, 0 < kernel h ω →
    out ω ⊆ compatible (lookup ω) (labels hash (withUnrestricted (child h) free))

theorem FixedInternalRun.mean_le {Ω : Type} [Fintype Ω] {k w : ℕ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^(k-37)))} (E : FixedInternalRun k w p out)
    (hk : 37 ≤ k) (hw : w ≤ 6) (sequence : SequentialChildren E.mass E.child) :
    (∑ ω, p ω * (out ω).card) ≤ 32 := by
  let a := (w+1)*(k-1)-3
  let Γ (h : Fin E.histories) := labels E.hash (withUnrestricted (E.child h) E.free)
  let coeff : ℝ := 2^(k-37+1)
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hlocal (h : Fin E.histories) :
      (∑ ω, E.kernel h ω * (out ω).card) ≤ 24 + coeff * density (Γ h) := by
    calc
      _ ≤ ∑ ω, E.kernel h ω * (compatible (E.lookup ω) (Γ h)).card := by
        apply Finset.sum_le_sum
        intro ω _
        rcases (E.kernel_nonneg h ω).eq_or_lt with hz | hpos
        · simp [← hz]
        · apply mul_le_mul_of_nonneg_left _ hpos.le
          exact_mod_cast Finset.card_le_card (E.fixed h ω hpos)
      _ ≤ _ := (E.ih h (Γ h)).trans_eq (by
        have hs : (E.seeds : ℝ) ≠ 0 := by exact_mod_cast E.seeds_pos.ne'
        dsimp [coeff, density]
        field_simp)
  have hd := fixed_density_le E.mass E.mass_nonneg E.total_mass E.child sequence E.free E.free_card
    E.seeds_pos E.hash
  have hmean := averageNodeCount_le E.mass_nonneg E.total_mass hcoeff E.marginal hlocal hd
  have hchoose : (1 : ℝ) ≤ (Nat.choose 7 w : ℝ) := by
    exact_mod_cast (Nat.choose_pos (n := 7) (k := w) (by omega : w ≤ 7))
  have hcap : coeff * ((32 : ℝ)^(7-w) * 2^(w*k) / 2^a) ≤ 8 := by
    calc
      _ = (coeff / 2^a) * ((32 : ℝ)^(7-w) * 2^(w*k)) := by ring
      _ ≤ (coeff / 2^a) * ((Nat.choose 7 w : ℝ) * ((32 : ℝ)^(7-w) * 2^(w*k))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hchoose
          (show 0 ≤ (32 : ℝ)^(7-w) * 2^(w*k) by positivity)
      _ ≤ _ := InternalCandidateCount.capacity hk hw
  exact hmean.trans (by linarith only [hcap])

/-- Conditional proof data for the bad subtrees selected before the second phase. At every
    nonempty history only the restricted children need a recursive light-support proof. -/
def BadTreeAt : ℕ → {Ω : Type} → [Fintype Ω] → (k : ℕ) →
    (Ω → ℝ) → (Ω → Finset (Fin (2^k))) → Prop
  | 0, _, _, k, p, out => Nonempty (LightLeafRun k p out)
  | depth+1, _, _, k, p, out =>
    ∃ (w : Fin 7) (E : FixedInternalRun (k+37) w.val p out)
      (order : InternalCandidateCount.ChildOrder E.child),
      ∀ i h, i ∉ E.free → 0 < prefixMass E.mass (order.before i) h →
        BadTreeAt depth (k+37) (atPrefix E.mass (order.before i) h) (fun x => E.child x i)

theorem BadTreeAt.mean_le {depth : ℕ} {Ω : Type} [Fintype Ω] {k : ℕ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^k))} (T : BadTreeAt depth k p out)
    (hp : ∀ ω, 0 ≤ p ω) : (∑ ω, p ω * (out ω).card) ≤ 32 := by
  induction depth generalizing Ω k with
  | zero =>
    obtain ⟨L⟩ := T
    exact light_leaf_count L.fiber L.light L.seeds_pos L.hash L.lookup out p hp L.represented L.ih
  | succ depth ih =>
    obtain ⟨w,E,order,below⟩ := T
    apply E.mean_le (by omega) (by have := w.isLt; omega)
    apply sequentialChildren_of_subtrees E.mass E.child E.mass_nonneg order.before order.past
    intro i h hpos
    by_cases hfree : i ∈ E.free
    · simp [E.free_empty _ _ hfree]
    · exact ih (below i h hfree hpos) (atPrefix_nonneg E.mass_nonneg _ _)

/-- Use the recursive full-support mean proof at the selected root children and zero-fill
    the unrestricted children, whose whole alphabet is accounted for in the density bound. -/
def badChildSequence {H : Type} [Fintype H] {m k depth : ℕ}
    {p : H → ℝ} (child : H → Fin m → Finset (Fin (2^k))) (hp : ∀ h, 0 ≤ p h)
    (order : InternalCandidateCount.ChildOrder child) (free : Finset (Fin m))
    (free_empty : ∀ h i, i ∈ free → child h i = ∅)
    (below : ∀ i h, i ∉ free → 0 < prefixMass p (order.before i) h →
      BadTreeAt depth k (atPrefix p (order.before i) h) (fun x => child x i)) :
    SequentialChildren p child := by
  apply sequentialChildren_of_subtrees p child hp order.before order.past
  intro i h hpos
  by_cases hfree : i ∈ free
  · simp [free_empty _ _ hfree]
  · exact (below i h hfree hpos).mean_le (atPrefix_nonneg hp _ _)

private theorem weighted_sqrt {H : Type} [Fintype H] (p x : H → ℝ)
    (hp : ∀ h, 0 ≤ p h) (hx : ∀ h, 0 ≤ x h) (hn : ∑ h, p h ≤ 1) :
    (∑ h, p h * Real.sqrt (x h)) ≤ Real.sqrt (∑ h, p h * x h) := by
  have hpx (h : H) := mul_nonneg (hp h) (hx h)
  calc
    _ = ∑ h, Real.sqrt (p h) * Real.sqrt (p h * x h) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Real.sqrt_mul (hp h), ← mul_assoc, Real.mul_self_sqrt (hp h)]
    _ ≤ Real.sqrt (∑ h, p h) * Real.sqrt (∑ h, p h * x h) :=
      Real.sum_sqrt_mul_sqrt_le Finset.univ hp hpx
    _ ≤ _ := by
      simpa only [Real.sqrt_one, one_mul] using mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _)

/-- A conditional second-phase root execution after a fixed first opening. Its child lists
    contain all valid outputs, including ones the sender never chooses to reveal. The latter
    restriction is important because the result concerns the full support. -/
structure RootRun {Ω : Type} [Fintype Ω] (m k w a : ℕ) (c : ℝ) (q : ℕ)
    (p : Ω → ℝ) (out : Ω → Finset (Fin (2^m))) where
  histories : ℕ
  mass : Fin histories → ℝ
  mass_nonneg : ∀ h, 0 ≤ mass h
  mass_le_one : ∑ h, mass h ≤ 1
  kernel : Fin histories → Ω → ℝ
  kernel_nonneg : ∀ h ω, 0 ≤ kernel h ω
  kernel_le_one : ∀ h, ∑ ω, kernel h ω ≤ 1
  marginal : ∀ ω, p ω = ∑ h, mass h * kernel h ω
  seeds : ℕ
  seeds_pos : 0 < seeds
  hash : Fin seeds → (Fin m → Fin (2^k)) → Fin (2^a)
  child : Fin histories → Fin m → Finset (Fin (2^k))
  sequence : SequentialChildren mass child
  free : Finset (Fin m)
  free_card : free.card = w
  lookup : Ω → Fin (2^m) → Fin seeds × Fin (2^a)
  represented : ∀ h ω, 0 < kernel h ω →
    out ω ⊆ compatible (lookup ω) (labels hash (withUnrestricted (child h) free))
  /-- External HNORV two-output estimate on a fixed label set and the same IH kernel. -/
  ihTwo : ∀ h (S : Finset (Fin seeds × Fin (2^a))),
    (∑ ω, if 2 ≤ (compatible (lookup ω) S).card then kernel h ω else 0) ≤
      c * (q : ℝ)^4 * Real.sqrt ((2 : ℝ)^m * density S)

def rate (m k w a : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  min 1 (c * (q : ℝ)^4 * Real.sqrt ((2 : ℝ)^m * (32^ (m-w) * 2^(w*k) / 2^a)))

theorem RootRun.rare {Ω : Type} [Fintype Ω] {m k w a q : ℕ} {c : ℝ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^m))}
    (R : RootRun m k w a c q p out) (hc : 0 ≤ c) :
    (∑ ω, if 2 ≤ (out ω).card then p ω else 0) ≤ rate m k w a c q := by
  let Γ h := labels R.hash (withUnrestricted (R.child h) R.free)
  let x (h : Fin R.histories) := (2 : ℝ)^m * density (Γ h)
  have hx (h) : 0 ≤ x h := mul_nonneg (by positivity) (density_nonneg _)
  have heq : (∑ ω, if 2 ≤ (out ω).card then p ω else 0) =
      ∑ h, R.mass h * ∑ ω, if 2 ≤ (out ω).card then R.kernel h ω else 0 := by
    classical
    calc
      _ = ∑ ω, ∑ h, R.mass h * (if 2 ≤ (out ω).card then R.kernel h ω else 0) := by
        apply Finset.sum_congr rfl
        intro ω _
        split <;> simp_all [R.marginal]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hlocal (h : Fin R.histories) :
      (∑ ω, if 2 ≤ (out ω).card then R.kernel h ω else 0) ≤ c * (q : ℝ)^4 * Real.sqrt (x h) := by
    refine le_trans (Finset.sum_le_sum (fun ω _ => ?_)) (R.ihTwo h (Γ h))
    rcases (R.kernel_nonneg h ω).eq_or_lt with hz | hpos
    · simp [← hz]
    · by_cases he : 2 ≤ (out ω).card
      · have hh := he.trans (Finset.card_le_card (R.represented h ω hpos))
        simp [he, hh, Γ]
      · simp only [he, ite_false]
        split <;> simp [hpos.le]
  have hmean : (∑ h, R.mass h * x h) ≤ (2 : ℝ)^m * (32^(m-w) * 2^(w*k) / 2^a) := by
    have hd := fixed_density_le R.mass R.mass_nonneg R.mass_le_one R.child R.sequence R.free R.free_card
      R.seeds_pos R.hash
    simp only [x, ← mul_assoc]
    calc
      _ = (2 : ℝ)^m * ∑ h, R.mass h * density (Γ h) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  rw [heq, rate]
  apply le_min
  · calc
      _ ≤ ∑ h, R.mass h * 1 := by
        apply Finset.sum_le_sum
        intro h _
        refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum (fun ω _ => ?_))
          (R.kernel_le_one h)) (R.mass_nonneg h)
        split <;> simp [R.kernel_nonneg]
      _ ≤ _ := by simpa using R.mass_le_one
  · calc
      _ ≤ ∑ h, R.mass h * (c * (q : ℝ)^4 * Real.sqrt (x h)) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hlocal h) (R.mass_nonneg h)
      _ = c * (q : ℝ)^4 * ∑ h, R.mass h * Real.sqrt (x h) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((weighted_sqrt R.mass x R.mass_nonneg hx R.mass_le_one).trans
        (Real.sqrt_le_sqrt hmean)) (by positivity)

/-- Root bound using the actual rounded second-phase hash length for `δ = 1/14`.
    The dyadic ratio keeps the integer floor exact. -/
def rootRate (m k : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  min 1 (c * (q : ℝ)^4 * Real.sqrt ((2 : ℝ)^(6*m) / 2^(k + m*k/42)))

theorem rate_le_rootRate (m k w : ℕ) {c : ℝ} (hc : 0 ≤ c) (q : ℕ) :
    rate m k w ((w+1)*k + m*k/42) c q ≤ rootRate m k c q := by
  unfold rate rootRate
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have hexp : (w+1)*k + m*k/42 = w*k + (k + m*k/42) := by ring
  have hnum : m + 5*(m-w) ≤ 6*m := by have := Nat.sub_le m w; omega
  calc
    _ = (2 : ℝ)^(m + 5*(m-w)) / 2^(k + m*k/42) := by
      rw [show (32 : ℝ) = 2^5 by norm_num, hexp, pow_add (2 : ℝ) (w*k) (k + m*k/42),
        pow_add (2 : ℝ) m (5*(m-w)), pow_mul]
      field_simp
      exact (pow_mul (2 : ℝ) 5 (m-w)).symm
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnum) (by positivity)

/-- The explicit real-exponent bound in v19, with `δ = 1/14`. -/
def manuscriptRate (m k : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  min 1 (c * (q : ℝ)^4 * (2 : ℝ)^(((6 : ℝ)*m + 1 - k - m*k/42)/2))

theorem rootRate_le_manuscriptRate (m k : ℕ) {c : ℝ} (hc : 0 ≤ c) (q : ℕ) :
    rootRate m k c q ≤ manuscriptRate m k c q := by
  unfold rootRate manuscriptRate
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hfloor : (↑(m*k) : ℝ) < 42 * (↑(m*k/42) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (m*k) (by norm_num : 0 < (42 : ℕ))
  push_cast at hfloor ⊢
  linarith only [hfloor]

/-- The same public opening mask cannot decode one root output to two opposite bits. -/
theorem two_of_opposite {α : Type} [DecidableEq α] (out : Finset α) (decode : α → Bool)
    {a b : α} (ha : a ∈ out) (hb : b ∈ out) (h₀ : decode a = false) (h₁ : decode b = true) :
    2 ≤ out.card := by
  have hab : a ≠ b := by intro eq; rw [eq, h₁] at h₀; contradiction
  have hsub : ({a,b} : Finset α) ⊆ out := by simp [Finset.insert_subset, ha, hb]
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

/-- Distributional link from the concrete stopped reflection to the second-phase cut.
    Each slot is conditioned on a complete first opening, before fresh child and IH coins.
    Good first openings need no rare-event bound. -/
structure StoppedCut {Ω α : Type} [Fintype Ω] {W sites : ℕ} (m k : ℕ) (c : ℝ) (q : ℕ)
    (p : Ω → ℝ) (trial : Ω → Fin W → Option α)
    (tree : Ω → ThresholdTree (Fin sites)) (heavy : Ω → Fin W → Finset (Fin sites)) where
  histories : ℕ
  mass : Fin W → Fin histories → ℝ
  mass_nonneg : ∀ j h, 0 ≤ mass j h
  mass_le_one : ∀ j, ∑ h, mass j h ≤ 1
  kernel : Fin W → Fin histories → Ω → ℝ
  kernel_nonneg : ∀ j h ω, 0 ≤ kernel j h ω
  marginal : ∀ j ω, p ω = ∑ h, mass j h * kernel j h ω
  threshold : Fin W → Fin histories → ℕ
  rootChild : Fin W → Fin histories → Fin m → ThresholdTree (Fin sites)
  firstHeavy : Fin W → Fin histories → Finset (Fin sites)
  prefixLaw : ∀ j h ω, 0 < kernel j h ω → trial ω j ≠ none →
    tree ω = ThresholdTree.node m (threshold j h) (rootChild j h) ∧ heavy ω j = firstHeavy j h
  outputs : Fin W → Fin histories → Ω → Finset (Fin (2^m))
  decode : Fin W → Fin histories → Ω → Fin (2^m) → Bool
  reflected : ∀ j h ω, 0 < kernel j h ω → trial ω j ≠ none →
    ∃ a b, a ∈ outputs j h ω ∧ b ∈ outputs j h ω ∧ decode j h ω a = false ∧ decode j h ω b = true
  conditionalRun : ∀ j h, 0 < mass j h →
    (∃ ω, 0 < kernel j h ω ∧ trial ω j ≠ none) →
    ¬ (ThresholdTree.node m (threshold j h) (rootChild j h)).covers (firstHeavy j h) →
    let v := threshold j h
    let w := m-v-1
    ∃ R : RootRun m k w ((w+1)*k + m*k/42) c q (kernel j h) (outputs j h),
      R.free = Finset.univ \ firstBad (badPositions (rootChild j h) (firstHeavy j h)) v

private theorem prefix_disintegrates {Ω : Type} [Fintype Ω] {H : ℕ}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (before : Ω → Fin H) (ω : Ω) :
    p ω = ∑ h, prefixMass p before h * atPrefix p before h ω := by
  have hs : p ω ≤ prefixMass p before (before ω) :=
    Finset.single_le_sum (fun x _ => hp x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  rw [Finset.sum_eq_single (before ω)]
  · simp only [atPrefix, ↓reduceIte]
    by_cases hz : prefixMass p before (before ω) = 0
    · rw [hz, zero_mul]
      exact le_antisymm (hz ▸ hs) (hp ω)
    · field_simp
  · intro h _ hh
    simp [atPrefix, Ne.symm hh]
  · simp

private theorem before_eq_of_positive {Ω : Type} [Fintype Ω] {H : ℕ}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (before : Ω → Fin H) {h : Fin H} {ω : Ω}
    (hpos : 0 < atPrefix p before h ω) : before ω = h ∧ 0 < p ω := by
  unfold atPrefix at hpos
  split at hpos
  · have hn : 0 ≤ prefixMass p before h := Finset.sum_nonneg fun ω _ => hp ω
    exact ⟨‹before ω = h›, ((div_pos_iff.mp hpos).resolve_right (fun h => hn.not_gt h.2)).1⟩
  · exact False.elim (lt_irrefl _ hpos)

set_option maxHeartbeats 800000 in
/-- Build the conditional root execution from the actual pre-IH prefix, the recursive
    proofs at the selected children, and the tuple witnessed by public verification. -/
def RootRun.ofPrefix {Ω : Type} [Fintype Ω] {H m k a v seeds depth q : ℕ} {c : ℝ}
    {p : Ω → ℝ} {out : Ω → Finset (Fin (2^m))}
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω ≤ 1) (before : Ω → Fin H)
    (hs : 0 < seeds) (hash : Fin seeds → (Fin m → Fin (2^k)) → Fin (2^a))
    (child : Fin H → Fin m → Finset (Fin (2^k)))
    (order : InternalCandidateCount.ChildOrder child)
    (bad : Finset (Fin m)) (hbad : v+1 ≤ bad.card)
    (free_empty : ∀ h i, i ∉ firstBad bad v → child h i = ∅)
    (below : ∀ i h, i ∈ firstBad bad v →
      0 < prefixMass (prefixMass p before) (order.before i) h →
      BadTreeAt depth k (atPrefix (prefixMass p before) (order.before i) h) (fun x => child x i))
    (lookup : Ω → Fin (2^m) → Fin seeds × Fin (2^a))
    (verify : ∀ ω, 0 < p ω → ∀ z ∈ out ω,
      ∃ x, (∀ i ∈ firstBad bad v, x i ∈ child (before ω) i) ∧
        (lookup ω z).2 = hash (lookup ω z).1 x)
    (ihTwo : ∀ h (S : Finset (Fin seeds × Fin (2^a))),
      (∑ ω, if 2 ≤ (compatible (lookup ω) S).card then atPrefix p before h ω else 0) ≤
        c * (q : ℝ)^4 * Real.sqrt ((2 : ℝ)^m * density S)) :
    RootRun m k (m-v-1) a c q p out := by
  let free := Finset.univ \ firstBad bad v
  have hm (h : Fin H) : 0 ≤ prefixMass p before h := Finset.sum_nonneg fun ω _ => hp ω
  refine ⟨H, prefixMass p before, hm, ?_, atPrefix p before, atPrefix_nonneg hp before, ?_,
    prefix_disintegrates hp before, seeds, hs, hash, child, ?_, free,
    SecondPhaseRawCut.free_card hbad, lookup, ?_, ihTwo⟩
  · unfold prefixMass
    rw [Finset.sum_fiberwise]
    exact ht
  · intro h
    rcases (hm h).eq_or_lt with hz | hpos
    · simp [atPrefix, ← hz]
    · exact (atPrefix_total p before h hpos).le
  · refine badChildSequence (depth := depth) child hm order free ?_ ?_
    · intro h i hi
      exact free_empty h i (Finset.mem_sdiff.mp hi).2
    · intro i h hi hpos
      classical
      have hbad' : i ∈ firstBad bad v := by
        by_contra hnot
        exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact below i h hbad' hpos
  · intro h ω hpos z hz
    obtain ⟨rfl, hω⟩ := before_eq_of_positive hp before hpos
    obtain ⟨x, hx, hverify⟩ := verify ω hω z hz
    simpa only [compatible, Finset.mem_filter, Finset.mem_univ, true_and] using
      compatible_of_selected_children (v := v) (z := z) (x := x)
        (lookup ω) hash (child (before ω)) bad hx hverify

/-- The stopping cut can use genuine conditional weights indexed by the actual first
    opening of a path. Zero-mass histories impose no obligations on the continuation. -/
def StoppedCut.ofPrefix {Ω α : Type} [Fintype Ω] {W sites m k q H : ℕ} {c : ℝ}
    {p : Ω → ℝ} {trial : Ω → Fin W → Option α}
    {tree : Ω → ThresholdTree (Fin sites)} {heavy : Ω → Fin W → Finset (Fin sites)}
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω ≤ 1)
    (before : Fin W → Ω → Fin H)
    (threshold : Fin W → Fin H → ℕ)
    (rootChild : Fin W → Fin H → Fin m → ThresholdTree (Fin sites))
    (firstHeavy : Fin W → Fin H → Finset (Fin sites))
    (prefixLaw : ∀ j ω, 0 < p ω → trial ω j ≠ none →
      tree ω = ThresholdTree.node m (threshold j (before j ω)) (rootChild j (before j ω)) ∧
      heavy ω j = firstHeavy j (before j ω))
    (outputs : Fin W → Fin H → Ω → Finset (Fin (2^m)))
    (decode : Fin W → Fin H → Ω → Fin (2^m) → Bool)
    (reflected : ∀ j ω, 0 < p ω → trial ω j ≠ none →
      ∃ a b, a ∈ outputs j (before j ω) ω ∧ b ∈ outputs j (before j ω) ω ∧
        decode j (before j ω) ω a = false ∧ decode j (before j ω) ω b = true)
    (run : ∀ j h, 0 < prefixMass p (before j) h →
      (∃ ω, 0 < atPrefix p (before j) h ω ∧ trial ω j ≠ none) →
      ¬ (ThresholdTree.node m (threshold j h) (rootChild j h)).covers (firstHeavy j h) →
      let v := threshold j h
      let w := m-v-1
      ∃ R : RootRun m k w ((w+1)*k + m*k/42) c q
          (atPrefix p (before j) h) (outputs j h),
        R.free = Finset.univ \ firstBad (badPositions (rootChild j h) (firstHeavy j h)) v) :
    StoppedCut m k c q p trial tree heavy := by
  refine ⟨H, fun j => prefixMass p (before j), fun j h => Finset.sum_nonneg fun ω _ => hp ω,
    fun j => ?_, fun j => atPrefix p (before j), fun j => atPrefix_nonneg hp (before j),
    fun j => prefix_disintegrates hp (before j), threshold, rootChild, firstHeavy, ?_, outputs,
    decode, ?_, run⟩
  · unfold prefixMass
    rw [Finset.sum_fiberwise]
    exact ht
  · intro j h ω hpos hj
    obtain ⟨rfl, hw⟩ := before_eq_of_positive hp (before j) hpos
    exact prefixLaw j ω hw hj
  · intro j h ω hpos hj
    obtain ⟨rfl, hw⟩ := before_eq_of_positive hp (before j) hpos
    exact reflected j ω hw hj

theorem StoppedCut.insufficient {Ω α : Type} [Fintype Ω] {W sites m k q : ℕ} {c : ℝ}
    {p : Ω → ℝ} {trial : Ω → Fin W → Option α}
    {tree : Ω → ThresholdTree (Fin sites)} {heavy : Ω → Fin W → Finset (Fin sites)}
    (D : StoppedCut m k c q p trial tree heavy) (hc : 0 ≤ c) (hW : 0 < W) :
    uniformStopMass p (fun ω j => trial ω j ≠ none ∧ ¬ (tree ω).covers (heavy ω j)) ≤
      rootRate m k c q := by
  classical
  let event (j : Fin W) (ω : Ω) := trial ω j ≠ none ∧ ¬ (tree ω).covers (heavy ω j)
  have hr : 0 ≤ rootRate m k c q := by unfold rootRate; positivity
  have conditional (j : Fin W) (h : Fin D.histories) (hm : 0 < D.mass j h) :
      (∑ ω, if event j ω then D.kernel j h ω else 0) ≤ rootRate m k c q := by
    by_cases hrun : (∃ ω, 0 < D.kernel j h ω ∧ trial ω j ≠ none) ∧
        ¬ (ThresholdTree.node m (D.threshold j h) (D.rootChild j h)).covers (D.firstHeavy j h)
    · obtain ⟨R, _⟩ := D.conditionalRun j h hm hrun.1 hrun.2
      refine ((Finset.sum_le_sum fun ω _ => ?_).trans (R.rare hc)).trans
        (rate_le_rootRate _ _ _ hc _)
      rcases (D.kernel_nonneg j h ω).eq_or_lt with hz | hpos
      · simp [← hz]
      · by_cases he : event j ω
        · obtain ⟨a,b,ha,hb,h₀,h₁⟩ := D.reflected j h ω hpos he.1
          simp [he, two_of_opposite _ _ ha hb h₀ h₁]
        · simp only [he, ite_false]
          split <;> simp [hpos.le]
    · have hzero (ω : Ω) : (if event j ω then D.kernel j h ω else 0) = 0 := by
        by_cases he : event j ω
        · have hz : D.kernel j h ω = 0 := by
            refine le_antisymm (le_of_not_gt ?_) (D.kernel_nonneg j h ω)
            intro hpos
            obtain ⟨htree, hheavy⟩ := D.prefixLaw j h ω hpos he.1
            have hf := he.2
            rw [htree, hheavy] at hf
            exact hrun ⟨⟨ω, hpos, he.1⟩, hf⟩
          simp [he, hz]
        · simp [he]
      simpa only [hzero, Finset.sum_const_zero] using hr
  have per_slot (j : Fin W) : (∑ ω, if event j ω then p ω else 0) ≤ rootRate m k c q := by
    calc
      _ = ∑ ω, ∑ h, D.mass j h * (if event j ω then D.kernel j h ω else 0) := by
        apply Finset.sum_congr rfl
        intro ω _
        split <;> simp_all [D.marginal j]
      _ = ∑ h, D.mass j h * ∑ ω, if event j ω then D.kernel j h ω else 0 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ h, D.mass j h * rootRate m k c q := by
        apply Finset.sum_le_sum
        intro h _
        rcases (D.mass_nonneg j h).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (conditional j h hpos) hpos.le
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        simpa using mul_le_mul_of_nonneg_right (D.mass_le_one j) hr
  unfold uniformStopMass
  apply (div_le_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr
  calc
    _ ≤ ∑ _j : Fin W, rootRate m k c q := Finset.sum_le_sum fun j _ => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) (per_slot j)
      dsimp only [event]
      by_cases h : trial ω j ≠ none ∧ ¬ (tree ω).covers (heavy ω j) <;> simp [h]
    _ = _ := by simp [mul_comm]

theorem StoppedCut.insufficient_manuscript {Ω α : Type} [Fintype Ω] {W sites m k q : ℕ} {c : ℝ}
    {p : Ω → ℝ} {trial : Ω → Fin W → Option α}
    {tree : Ω → ThresholdTree (Fin sites)} {heavy : Ω → Fin W → Finset (Fin sites)}
    (D : StoppedCut m k c q p trial tree heavy) (hc : 0 ≤ c) (hW : 0 < W) :
    uniformStopMass p (fun ω j => trial ω j ≠ none ∧ ¬ (tree ω).covers (heavy ω j)) ≤
      manuscriptRate m k c q :=
  (D.insufficient hc hW).trans (rootRate_le_manuscriptRate m k hc q)

/-- Assemble leaf coverage with the proved raw-cut bound in the `insufficient` field. -/
def StoppedCut.toLeafOpeningCover {Ω α : Type} [Fintype Ω] {W sites m k q : ℕ} {c : ℝ}
    {p : Ω → ℝ} {trial : Ω → Fin W → Option α}
    {tree : Ω → ThresholdTree (Fin sites)} {heavy : Ω → Fin W → Finset (Fin sites)}
    (D : StoppedCut m k c q p trial tree heavy) (hc : 0 ≤ c) (hW : 0 < W)
    {candidates : Ω → Finset α} (listed : Ω → Fin W → Finset (Fin sites))
    (acceptedOpening : ∀ ω, 0 < p ω → ∀ j a, trial ω j = some a → ∃ t : OpenedTree (Fin sites) α,
      t.value = a ∧ t.shape = tree ω ∧ t.valid ∧ t.marked (listed ω j) ∧
      ∀ z, t.allows z ↔ z ∈ candidates ω)
    {leafMiss finiteErr : ℝ} (hErr : rootRate m k c q ≤ finiteErr)
    (sourceMarginals : (∑ i : Fin sites, uniformStopMass p (fun ω j =>
      trial ω j ≠ none ∧ i ∈ heavy ω j ∧ i ∉ listed ω j)) ≤ leafMiss) :
    LeafOpeningCover sites p candidates trial leafMiss finiteErr where
  tree := tree
  heavy := heavy
  listed := listed
  acceptedOpening := acceptedOpening
  insufficient := (D.insufficient hc hW).trans hErr
  sourceMarginals := sourceMarginals

end
end OwfCommit.SecondPhaseRawCut
