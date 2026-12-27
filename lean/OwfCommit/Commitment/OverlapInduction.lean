import OwfCommit.Commitment.OverlapBound
import OwfCommit.Extraction.SourceBucket

/-!
# Overlap thresholds for a tree with seven children per node

A suitable threshold preserves the cover and at least doubles the lower bound on overlap
until it reaches 1/14. One list of thresholds gives the bound at every level from the source
to the root.
-/
namespace OwfCommit.Overlap

variable {α : Type*} [Fintype α]

/-- Probability of a Boolean event under the finite weight function. -/
noncomputable def childMass (w : α → ℝ) (b : α → Bool) : ℝ :=
  ∑ x, if b x then w x else 0

/-- Expectation over independent children with common law w. The counts are,
respectively, the number outside the second set and the number in the first set. -/
noncomputable def iidCounts (w : α → ℝ) (first second : α → Bool) :
    ℕ → (ℕ → ℕ → ℝ) → ℝ
  | 0, f => f 0 0
  | n+1, f => ∑ x, w x * iidCounts w first second n
      (fun l h => f (l + (!second x).toNat) (h + (first x).toNat))

private noncomputable def binomialMean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => p * binomialMean p n (fun k => f (k+1)) + (1-p) * binomialMean p n f

private theorem split_mean (w : α → ℝ) (hw : ∑ x, w x = 1) (b : α → Bool) (u v : ℝ) :
    (∑ x, w x * (if b x then u else v)) = childMass w b * u + (1-childMass w b) * v := by
  unfold childMass
  rw [← hw]
  simp_rw [sub_mul, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases b x <;> simp

private theorem low_marginal (w : α → ℝ) (hw : ∑ x, w x = 1) (first second : α → Bool)
    (n : ℕ) (f : ℕ → ℝ) :
    iidCounts w first second n (fun l _ => f l) =
      binomialMean (childMass w (fun x => !second x)) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iidCounts, binomialMean, ih]
    rw [← split_mean w hw (fun x => !second x)]
    apply Finset.sum_congr rfl
    intro x _
    cases second x <;> simp

private theorem high_marginal (w : α → ℝ) (hw : ∑ x, w x = 1) (first second : α → Bool)
    (n : ℕ) (f : ℕ → ℝ) :
    iidCounts w first second n (fun _ h => f h) = binomialMean (childMass w first) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iidCounts, binomialMean, ih]
    rw [← split_mean w hw first]
    apply Finset.sum_congr rfl
    intro x _
    cases first x <;> simp

private theorem ordered_congr (w : α → ℝ) (first second : α → Bool)
    (cover : ∀ x, first x = true ∨ second x = true) (n : ℕ) (f g : ℕ → ℕ → ℝ)
    (eqv : ∀ l h, l ≤ h → f l h = g l h) :
    iidCounts w first second n f = iidCounts w first second n g := by
  induction n generalizing f g with
  | zero => exact eqv 0 0 le_rfl
  | succ n ih =>
    simp only [iidCounts]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply ih
    intro l h hlh
    apply eqv
    apply Nat.add_le_add hlh
    rcases cover x with hx | hx <;> cases hs : second x <;> simp_all

private theorem sub_mean (w : α → ℝ) (first second : α → Bool) (n : ℕ)
    (f g : ℕ → ℕ → ℝ) :
    iidCounts w first second n (fun l h => f l h - g l h) =
      iidCounts w first second n f - iidCounts w first second n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [iidCounts, ih, mul_sub, Finset.sum_sub_distrib]

private def below (j k : ℕ) : ℝ := if k ≤ j then 1 else 0

set_option maxHeartbeats 6000000 in
private theorem binomial_cdf (p : ℝ) (j : Fin 7) :
    binomialMean p 7 (below j.val) = (cdf 7 j.val).eval p := by
  fin_cases j <;>
    norm_num [binomialMean, below, cdf, Finset.sum_range_succ, bernsteinPolynomial, Nat.choose] <;>
    ring

theorem counts_cdf_difference (w : α → ℝ) (hw : ∑ x, w x = 1) (first second : α → Bool)
    (cover : ∀ x, first x = true ∨ second x = true) (j : Fin 7) :
    iidCounts w first second 7 (fun l h => if l ≤ j.val ∧ j.val < h then 1 else 0) =
      (cdf 7 j.val).eval (childMass w (fun x => !second x)) -
        (cdf 7 j.val).eval (childMass w first) := by
  rw [← binomial_cdf, ← binomial_cdf, ← low_marginal w hw first second,
    ← high_marginal w hw first second, ← sub_mean]
  apply ordered_congr _ _ _ cover
  intro l h hlh
  unfold below
  split_ifs <;> norm_num <;> omega

/-- A pointwise cover and a normalized finite child distribution suffice:
the two binomial marginals follow from the iid sampling law above. -/
theorem seven_child_overlap (w : α → ℝ) (wn : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (first second : α → Bool) (cover : ∀ x, first x = true ∨ second x = true) :
    ∃ j : Fin 7, min (2 * childMass w (fun x => first x && second x)) (1/14) ≤
      iidCounts w first second 7 (fun l h => if l ≤ j.val ∧ j.val < h then 1 else 0) := by
  let a := childMass w (fun x => !second x)
  let c := childMass w (fun x => first x && second x)
  have nonneg (b : α → Bool) : 0 ≤ childMass w b := by
    apply Finset.sum_nonneg
    intro x _
    split <;> simp [wn]
  have union : childMass w first = a+c := by
    unfold a c childMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases cover x with hf | hs
    · cases hs : second x <;> simp [hf,hs]
    · simp [hs]
  have total : a+c ≤ 1 := by
    rw [← union, ← hw]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp [wn]
  obtain ⟨j, hj⟩ := seven_cdf_overlap (nonneg _) (nonneg _) total
  refine ⟨j, ?_⟩
  rw [counts_cdf_difference w hw first second cover, union]
  exact hj

noncomputable def tupleLaw (w : α → ℝ) {n : ℕ} (xs : Fin n → α) : ℝ := ∏ i, w (xs i)

def tupleCount (b : α → Bool) {n : ℕ} (xs : Fin n → α) : ℕ := ∑ i, (b (xs i)).toNat

/-- The recursive expectation equals the sum over actual tuples, assigning each
tuple the product of its coordinate weights. -/
theorem iidCounts_eq_product (w : α → ℝ) (first second : α → Bool) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    iidCounts w first second n f = ∑ xs : Fin n → α, tupleLaw w xs *
      f (tupleCount (fun x => !second x) xs) (tupleCount first xs) := by
  induction n generalizing f with
  | zero => simp [iidCounts, tupleLaw, tupleCount]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [iidCounts, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro xs _
    simp only [Fin.consEquiv_apply, tupleLaw, tupleCount, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, mul_assoc, Nat.add_comm]

theorem tupleLaw_total (w : α → ℝ) (hw : ∑ x, w x = 1) (n : ℕ) :
    ∑ xs : Fin n → α, tupleLaw w xs = 1 := by
  let b : α → Bool := fun _ => true
  have h (k : ℕ) : iidCounts w b b k (fun _ _ => 1) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [iidCounts, ih] using hw
  simpa only [iidCounts_eq_product, mul_one] using h n

omit [Fintype α] in
private theorem complementary_counts (b : α → Bool) {n : ℕ} (xs : Fin n → α) :
    tupleCount b xs + tupleCount (fun x => !b x) xs = n := by
  unfold tupleCount
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      cases hb : b (xs i) <;> simp [hb]
    _ = n := by simp

def parentFirst (first : α → Bool) (j : Fin 7) (xs : Fin 7 → α) : Bool :=
  decide (j.val < tupleCount first xs)

def parentSecond (second : α → Bool) (j : Fin 7) (xs : Fin 7 → α) : Bool :=
  decide (7-j.val ≤ tupleCount second xs)

omit [Fintype α] in
theorem parent_cover (first second : α → Bool)
    (cover : ∀ x, first x = true ∨ second x = true) (j : Fin 7) (xs : Fin 7 → α) :
    parentFirst first j xs = true ∨ parentSecond second j xs = true := by
  have ordered : tupleCount (fun x => !second x) xs ≤ tupleCount first xs := by
    apply Finset.sum_le_sum
    intro i _
    rcases cover (xs i) with hf | hs
    · cases hs : second (xs i) <;> simp [hf,hs]
    · simp [hs]
  simp only [parentFirst, parentSecond, decide_eq_true_eq]
  have := complementary_counts second xs
  omega

/-- One threshold on seven explicit product coordinates gives a cover everywhere
and the claimed lower bound on the mass of the intersection. -/
theorem seven_product_overlap (w : α → ℝ) (wn : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (first second : α → Bool) (cover : ∀ x, first x = true ∨ second x = true) :
    ∃ j : Fin 7, (∀ xs, parentFirst first j xs = true ∨ parentSecond second j xs = true) ∧
      min (2 * childMass w (fun x => first x && second x)) (1/14) ≤
        childMass (tupleLaw w) (fun xs => parentFirst first j xs && parentSecond second j xs) := by
  obtain ⟨j, hj⟩ := seven_child_overlap w wn hw first second cover
  refine ⟨j, parent_cover _ _ cover j, hj.trans_eq ?_⟩
  rw [iidCounts_eq_product]
  unfold childMass
  apply Finset.sum_congr rfl
  intro xs _
  have hcut : tupleCount (fun x => !second x) xs ≤ j.val ↔ 7-j.val ≤ tupleCount second xs := by
    have := complementary_counts second xs
    omega
  simp only [parentFirst, parentSecond, Bool.and_eq_true, decide_eq_true_eq, hcut]
  split_ifs <;> simp_all

/-- Iterating the step at successive levels preserves the cap after it is reached. -/
theorem overlap_levels (c : ℕ → ℝ) (u : ℝ) (initial : u ≤ c 0)
    (step : ∀ k, min (2*c k) (1/14) ≤ c (k+1)) (k : ℕ) :
    min (2^k * u) (1/14) ≤ c k := by
  induction k with
  | zero => simpa using (min_le_left u (1/14)).trans initial
  | succ k ih =>
    apply le_trans _ (step k)
    apply le_min
    · rcases le_total (2^k * u) (1/14) with h | h
      · rw [min_eq_left h] at ih
        exact (min_le_left ..).trans (by rw [pow_succ]; linarith)
      · rw [min_eq_right h] at ih
        exact (min_le_right ..).trans (by linarith)
    · exact min_le_right ..

/-- A finite input space, its probability weights, and the two threshold sets. -/
structure Level where
  Carrier : Type
  [finite : Fintype Carrier]
  weight : Carrier → ℝ
  first : Carrier → Bool
  second : Carrier → Bool

attribute [instance] Level.finite

structure Level.Valid (s : Level) : Prop where
  nonneg : ∀ x, 0 ≤ s.weight x
  total : ∑ x, s.weight x = 1
  cover : ∀ x, s.first x = true ∨ s.second x = true

noncomputable def Level.overlap (s : Level) : ℝ :=
  childMass s.weight fun x => s.first x && s.second x

noncomputable def Level.parent (s : Level) (j : Fin 7) : Level where
  Carrier := Fin 7 → s.Carrier
  finite := inferInstance
  weight := tupleLaw s.weight
  first := parentFirst s.first j
  second := parentSecond s.second j

theorem Level.Valid.parent {s : Level} (v : s.Valid) (j : Fin 7) : (s.parent j).Valid where
  nonneg xs := by
    change 0 ≤ ∏ i, s.weight (xs i)
    exact Finset.prod_nonneg fun i _ => v.nonneg (xs i)
  total := tupleLaw_total s.weight v.total 7
  cover := parent_cover s.first s.second v.cover j

noncomputable def Level.follow (s : Level) (js : List (Fin 7)) : Level :=
  js.foldl Level.parent s

theorem Level.Valid.follow {s : Level} (v : s.Valid) (js : List (Fin 7)) : (s.follow js).Valid := by
  induction js generalizing s with
  | nil => exact v
  | cons j js ih => exact ih (v.parent j)

private theorem capped_step {x y : ℝ} (h : min x (1/14) ≤ y) :
    min (2*x) (1/14) ≤ min (2*y) (1/14) := by
  apply le_min _ (min_le_right ..)
  rcases le_total x (1/14) with hx | hx
  · rw [min_eq_left hx] at h
    exact (min_le_left ..).trans (by linarith)
  · rw [min_eq_right hx] at h
    exact (min_le_right ..).trans (by linarith)

/-- The same list of public thresholds witnesses the overlap bound for every
prefix. Its entries run from the source towards the root. -/
theorem exists_threshold_list (s : Level) (v : s.Valid) (u : ℝ) (hs : u ≤ s.overlap)
    (depth : ℕ) : ∃ js : List (Fin 7), js.length = depth ∧
      ∀ k ≤ depth, min (2^k * u) (1/14) ≤ (s.follow (js.take k)).overlap := by
  induction depth with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simpa [Level.follow] using (min_le_left u (1/14)).trans hs
  | succ d ih =>
    obtain ⟨js, hlen, hp⟩ := ih
    let prev := s.follow js
    have hv : prev.Valid := v.follow js
    obtain ⟨j, _, next⟩ :=
      seven_product_overlap prev.weight hv.nonneg hv.total prev.first prev.second hv.cover
    change min (2*prev.overlap) (1/14) ≤ (prev.parent j).overlap at next
    refine ⟨js ++ [j], by simp [hlen], ?_⟩
    intro k hk
    by_cases h : k ≤ d
    · rw [List.take_append_of_le_length (by omega : k ≤ js.length)]
      exact hp k h
    · have heq : k = d+1 := by omega
      subst k
      have hprev := hp d le_rfl
      rw [List.take_of_length_le (by omega : js.length ≤ d)] at hprev
      have hb := (capped_step hprev).trans next
      rw [List.take_of_length_le (by simp [hlen])]
      simpa [Level.follow, List.foldl_append, prev, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hb

/-- The zeroth level uses a uniform n-bit input and the source's dyadic sets. -/
noncomputable def sourceLevel {n : ℕ} {Y : Type*} (f : Bits n → Y) (t : ℕ) : Level := by
  classical
  exact { Carrier := Bits n, finite := inferInstance, weight := fun _ => 1/(2 : ℝ)^n
          first := fun x => decide (SourceBucket.first f t x)
          second := fun x => decide (SourceBucket.second f t x) }

/-- For each function and depth, a single choice of source bucket and threshold
list gives a pointwise cover and the stated mass at every level of the tree. -/
theorem exists_source_grid {n : ℕ} {Y : Type*} (hn : 0 < n) (f : Bits n → Y) (depth : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ ∃ js : List (Fin 7), js.length = depth ∧ ∀ k ≤ depth,
      let level := (sourceLevel f t).follow (js.take k)
      (∀ x, level.first x = true ∨ level.second x = true) ∧
        min (2^k / (n : ℝ)) (1/14) ≤ level.overlap := by
  classical
  obtain ⟨t, ht, htn, cover, mass⟩ := SourceBucket.exists_source_threshold hn f
  have v : (sourceLevel f t).Valid := by
    constructor
    · intro x
      dsimp [sourceLevel]
      positivity
    · change (∑ _x : Bits n, 1/(2 : ℝ)^n) = 1
      have card : Fintype.card (Bits n) = 2^n := by simp [Bits]
      simp [card]
    · intro x
      simpa [sourceLevel] using cover x
  have start : 1 / (n : ℝ) ≤ (sourceLevel f t).overlap := by
    rw [SourceBucket.uniformMass_eq_sum] at mass
    apply mass.trans_eq
    unfold Level.overlap childMass
    dsimp [sourceLevel]
    apply Finset.sum_congr _ _
    · ext x
      constructor <;> intro _ <;> exact Finset.mem_univ x
    · intro x _
      by_cases hf : SourceBucket.first f t x <;> by_cases hs : SourceBucket.second f t x <;>
        simp [hf, hs]
  obtain ⟨js, hlen, hp⟩ := exists_threshold_list _ v _ start depth
  refine ⟨t, ht, htn, js, hlen, ?_⟩
  intro k hk
  refine ⟨(v.follow (js.take k)).cover, ?_⟩
  simpa [div_eq_mul_inv] using hp k hk

end OwfCommit.Overlap
