import OwfCommit.Commitment.InterleavedHiding
import OwfCommit.Commitment.AdaptiveMask

/-!
# Seeded extraction for original-weight transcript laws

The input arrays are joint masses, with an arbitrary finite public view and
possible abort mass. The published label retains the independent uniform seed.
-/

namespace OwfCommit.SeededTreeHiding

open scoped BigOperators
open InteractiveHashing (sqrtCollision)

noncomputable section

attribute [local instance] Classical.propDecidable

variable {X S B : Type} [Fintype X] [Fintype S] [Nonempty S] [Fintype B] [Nonempty B]

local notation "sCount" => (Fintype.card S : ℝ)
local notation "bCount" => (Fintype.card B : ℝ)
local notation "qCount" => (Fintype.card (S × B) : ℝ)

/-- Exact two-universality of the fresh seed. Only the collision property of
pairwise independent hashing is used by this proof. -/
def UniformCollisions (hash : S → X → B) : Prop := by
  classical
  exact ∀ x x', x ≠ x' →
    (∑ s, if hash s x = hash s x' then (1 : ℝ) else 0) = sCount / bCount

/-- Original-weight law of the public seed and hashed output. -/
def label (hash : S → X → B) (p : X → ℝ) (z : S × B) : ℝ :=
  InterleavedHiding.push (hash z.1) p z.2 / sCount

/-- Uniform label with the same original mass as the real input. -/
def uniform (p : X → ℝ) (_ : S × B) : ℝ := (∑ x, p x) / qCount

omit [Nonempty S] [Nonempty B] in
private theorem count_prod : qCount = sCount * bCount := by
  simp only [Fintype.card_prod, Nat.cast_mul]

omit [Nonempty S] [Nonempty B] in
private theorem sum_push (h : X → B) (p : X → ℝ) :
    (∑ b, InterleavedHiding.push h p b) = ∑ x, p x := by
  classical
  unfold InterleavedHiding.push
  rw [Finset.sum_comm]
  simp [eq_comm]

omit [Nonempty B] in
theorem sum_label (hash : S → X → B) (p : X → ℝ) :
    (∑ z, label hash p z) = ∑ x, p x := by
  simp only [label, Fintype.sum_prod_type, ← Finset.sum_div, sum_push,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

omit [Fintype X] [Nonempty S] [Nonempty B] in
private theorem indicator_product (h : X → B) (x x' : X) (a b : ℝ) :
    (∑ y, (if h x = y then a else 0) * (if h x' = y then b else 0)) =
      if h x = h x' then a * b else 0 := by
  classical
  rw [Finset.sum_eq_single (h x)]
  · by_cases he : h x = h x' <;> simp [he, eq_comm]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [Nonempty S] [Nonempty B] in
private theorem sum_push_sq (h : X → B) (p : X → ℝ) :
    (∑ b, InterleavedHiding.push h p b ^ 2) =
      ∑ x, ∑ x', if h x = h x' then p x * p x' else 0 := by
  classical
  simp only [InterleavedHiding.push, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ => indicator_product h x x' (p x) (p x')

omit [Nonempty S] [Nonempty B] in
private theorem sum_pairs (hash : S → X → B) (hu : UniformCollisions hash) (p : X → ℝ) :
    (∑ x, ∑ x', ∑ s, if hash s x = hash s x' then p x * p x' else 0) =
      (sCount / bCount) * (∑ x, p x) ^ 2 +
        (sCount - sCount / bCount) * ∑ x, p x ^ 2 := by
  classical
  have each (x x' : X) :
      (∑ s, if hash s x = hash s x' then p x * p x' else 0) =
        (sCount / bCount) * (p x * p x') +
          if x = x' then (sCount - sCount / bCount) * p x ^ 2 else 0 := by
    by_cases h : x = x'
    · subst x'
      simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · have hs : (∑ s, if hash s x = hash s x' then p x * p x' else 0) =
          (∑ s, if hash s x = hash s x' then (1 : ℝ) else 0) * (p x * p x') := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        split <;> simp_all
      rw [hs, hu x x' h, ite_eq_right h, add_zero]
  simp only [each, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, ← pow_two]

/-- Exact collision moment of the retained seed and hash value. -/
theorem sum_label_sq (hash : S → X → B) (hu : UniformCollisions hash) (p : X → ℝ) :
    (∑ z, label hash p z ^ 2) = ((∑ x, p x) ^ 2 + (bCount - 1) * ∑ x, p x ^ 2) / qCount := by
  classical
  have hs : sCount ≠ 0 := by positivity
  have hb : bCount ≠ 0 := by positivity
  simp only [label, Fintype.sum_prod_type, div_pow, ← Finset.sum_div, sum_push_sq]
  rw [Finset.sum_comm]
  simp_rw [show (∑ x, ∑ z, ∑ x', if hash z x = hash z x' then p x * p x' else 0) =
      ∑ x, ∑ x', ∑ z, if hash z x = hash z x' then p x * p x' else 0 from
    Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  rw [sum_pairs hash hu p, count_prod]
  field_simp

/-- Exact squared deviation from uniform at each public history. -/
theorem centered_sq (hash : S → X → B) (hu : UniformCollisions hash) (p : X → ℝ) :
    (∑ z, (label hash p z - uniform p z) ^ 2) =
      (bCount - 1) / qCount * ∑ x, p x ^ 2 := by
  have hq : qCount ≠ 0 := by positivity
  let c : ℝ := (∑ x, p x) / qCount
  have expand (z : S × B) : (label hash p z - uniform p z) ^ 2 =
      label hash p z ^ 2 - 2 * c * label hash p z + c ^ 2 := by
    unfold uniform c
    ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_label_sq hash hu p, sum_label]
  dsimp only [c]
  field_simp
  ring

private theorem card_sub_nonneg : 0 ≤ bCount - 1 := by
  exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := B))

/-- Per-history extraction bound in the form needed by the weighted public view. -/
theorem sum_abs_label_sub_uniform (hash : S → X → B) (hu : UniformCollisions hash)
    (p : X → ℝ) :
    (∑ z, |label hash p z - uniform p z|) ≤ Real.sqrt (bCount - 1) * sqrtCollision p := by
  have hq : qCount ≠ 0 := by positivity
  rw [sqrtCollision, ← Real.sqrt_mul (card_sub_nonneg (B := B))]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (S × B)))
    (f := fun z => |label hash p z - uniform p z|)
  simp only [Finset.card_univ, sq_abs, centered_sq hash hu p] at h
  convert h using 1
  field_simp

variable {V : Type} [Fintype V]

/-- The strong seeded-extraction bound on the original-weight joint law. -/
theorem extraction (hash : S → X → B) (hu : UniformCollisions hash) (p : V → X → ℝ) :
    MaskHiding.totalVariation (fun z : V × (S × B) => label hash (p z.1) z.2)
      (fun z : V × (S × B) => uniform (S := S) (B := B) (p z.1) z.2) ≤
      (Real.sqrt (bCount - 1) / 2) * ∑ v, sqrtCollision (p v) := by
  unfold MaskHiding.totalVariation
  rw [Fintype.sum_prod_type, div_mul_eq_mul_div, Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun v _ => sum_abs_label_sub_uniform hash hu (p v)) (by norm_num)

/-- Seeded extraction also controls the mean collision quantity handed to
the next interactive-hashing node. -/
theorem label_collision_le (hash : S → X → B) (hu : UniformCollisions hash)
    (p : V → X → ℝ) (hp : ∀ v x, 0 ≤ p v x) (mass : ∑ v, ∑ x, p v x ≤ 1) :
    (∑ v, sqrtCollision (label hash (p v))) ≤
      (1 + Real.sqrt (bCount - 1) * ∑ v, sqrtCollision (p v)) / Real.sqrt qCount := by
  have each (v : V) : sqrtCollision (label hash (p v)) ≤
      ((∑ x, p v x) + Real.sqrt (bCount - 1) * sqrtCollision (p v)) / Real.sqrt qCount := by
    have hm : 0 ≤ ∑ x, p v x := Finset.sum_nonneg fun x _ => hp v x
    let d := (bCount - 1) * ∑ x, p v x ^ 2
    have hd : 0 ≤ d := mul_nonneg (card_sub_nonneg (B := B))
      (Finset.sum_nonneg fun x _ => sq_nonneg _)
    unfold sqrtCollision
    rw [sum_label_sq hash hu (p v), Real.sqrt_div (add_nonneg (sq_nonneg _) hd)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_mul (card_sub_nonneg (B := B))]
    conv_rhs => rw [← Real.sqrt_sq hm]
    generalize hA : (∑ x, p v x) ^ 2 = A
    change √(A + d) ≤ √A + √d
    have hA' : 0 ≤ A := hA ▸ sq_nonneg _
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.mul_self_sqrt hA', Real.mul_self_sqrt hd,
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg d)]
  calc
    _ ≤ ∑ v, ((∑ x, p v x) + Real.sqrt (bCount - 1) * sqrtCollision (p v)) /
        Real.sqrt qCount := Finset.sum_le_sum fun v _ => each v
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (add_le_add mass le_rfl) (Real.sqrt_nonneg _)

/-- Three bits of source collision slack yield the collision bound for the
seeded label needed by the next interactive-hashing level. -/
theorem label_collision_le_of_slack (hash : S → X → B) (hu : UniformCollisions hash)
    (p : V → X → ℝ) (hp : ∀ v x, 0 ≤ p v x) (mass : ∑ v, ∑ x, p v x ≤ 1)
    (slack : (∑ v, sqrtCollision (p v)) ≤ (Real.sqrt (8 * bCount))⁻¹) :
    (∑ v, sqrtCollision (label hash (p v))) ≤ Real.sqrt 2 / Real.sqrt qCount := by
  have bpos : 0 < bCount := by positivity
  have coeff : Real.sqrt (bCount - 1) * (Real.sqrt (8 * bCount))⁻¹ ≤ (Real.sqrt 8)⁻¹ := by
    calc
      _ ≤ Real.sqrt bCount * (Real.sqrt (8 * bCount))⁻¹ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), mul_inv, ← mul_assoc,
          mul_comm (Real.sqrt bCount) ((Real.sqrt 8)⁻¹), mul_assoc,
          mul_inv_cancel₀ ((Real.sqrt_pos_of_pos bpos).ne'), mul_one]
  have s8 : (5 : ℝ) / 2 ≤ Real.sqrt 8 := Real.le_sqrt_of_sq_le (by norm_num)
  have s2 : (7 : ℝ) / 5 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have gap : (Real.sqrt 8)⁻¹ ≤ (2 : ℝ) / 5 := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith
  apply (label_collision_le hash hu p hp mass).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith [((mul_le_mul_of_nonneg_left slack (Real.sqrt_nonneg _)).trans coeff).trans gap]

omit [Fintype X] [Nonempty S] [Fintype B] [Nonempty B] in
/-- A set of possible source values covers at most one public hash label per
seed and value. This applies in particular at zero hash width. -/
theorem label_density (hash : S → X → B) (support : Finset X) :
    ((Finset.univ ×ˢ support).image (fun z : S × X => (z.1, hash z.1 z.2))).card ≤
      Fintype.card S * support.card := by
  exact (Finset.card_image_le).trans_eq (by simp)

namespace Root

open InteractiveHashing

/-- An arbitrary finite randomized triangular receiver with possible abort.
At each history it chooses a suffix, observes the next response, and continues.
Its weights can be the outcome probabilities of measurements on a retained
receiver and reference state conditional on the public history. -/
def Receiver : ℕ → ℕ → Type
  | 0, _ => ℝ
  | m + 1, k => (Bits (k + m) → ℝ) × (Bits (k + m) → Bool → Receiver m k)

set_option allowUnsafeReducibility true in
attribute [local reducible] Receiver InteractiveHashing.PublicTranscript

/-- Each root receiver decision is a substochastic kernel. -/
def valid : {m k : ℕ} → Receiver m k → Prop
  | 0, _, keep => 0 ≤ keep ∧ keep ≤ 1
  | _ + 1, _, (w, next) => (∀ h, 0 ≤ w h) ∧ (∑ h, w h) ≤ 1 ∧ ∀ h c, valid (next h c)

/-- Probability of just the receiver's decisions along the given public path. -/
def weight : {m k : ℕ} → Receiver m k → PublicTranscript m k → ℝ
  | 0, _, keep, _ => keep
  | _ + 1, _, (w, next), ((h, c), t) => w h * weight (next h c) t

theorem weight_nonneg {m k} (R : Receiver m k) (hR : valid R) (t : PublicTranscript m k) :
    0 ≤ weight R t := by
  induction m with
  | zero => exact hR.1
  | succ m ih =>
    change (Bits (k + m) → ℝ) × (Bits (k + m) → Bool → Receiver m k) at R
    change (Bits (k + m) × Bool) × PublicTranscript m k at t
    obtain ⟨w, next⟩ := R
    obtain ⟨⟨h, c⟩, t⟩ := t
    exact mul_nonneg (hR.1 h) (ih (next h c) (hR.2.2 h c) t)

@[instance_reducible] def transcriptFintype : (m k : ℕ) → Fintype (PublicTranscript m k)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | m + 1, k =>
    letI := transcriptFintype m k
    inferInstanceAs (Fintype ((Bits (k + m) × Bool) × PublicTranscript m k))

instance {m k : ℕ} : Fintype (PublicTranscript m k) := transcriptFintype m k

/-- For each input label, back-substitution tests compatibility with the
public transcript and output index. -/
def kernel {m k : ℕ} (R : Receiver m k) (y : Bits (k + m)) (o : PublicTranscript m k × Bits k) : ℝ :=
  if lookup o.1 o.2 = y then weight R o.1 else 0

theorem kernel_nonneg {m k} (R : Receiver m k) (hR : valid R) (y o) : 0 ≤ kernel R y o := by
  unfold kernel
  split
  · exact weight_nonneg R hR o.1
  · exact le_rfl

private theorem root_compatibility {m k} (y : Bits (k + m + 1))
    (h : Bits (k + m)) (c : Bool) (t : PublicTranscript m k) (d : Bits k) :
    lookup (m := m+1) (k := k) ((h, c), t) d = y ↔
      c = innerProduct (cons true h) y ∧ lookup t d = Fin.tail y := by
  constructor
  · intro hy
    have ht := congrArg Fin.tail hy
    change Fin.tail (cons (xor c (innerProduct h (lookup t d))) (lookup t d)) = Fin.tail y at ht
    rw [Fin.tail_cons] at ht
    refine ⟨?_, ht⟩
    have hr := honest_lookup (m := m+1) (k := k) ((h, c), t) d
    rw [hy] at hr
    exact (congrArg (fun pv : PublicTranscript (m+1) k => pv.1.2) hr).symm
  · rintro ⟨rfl, ht⟩
    change cons (xor (innerProduct (cons true h) y) (innerProduct h (lookup t d))) (lookup t d) = y
    rw [ht]
    simp [innerProduct]

theorem kernel_mass {m k} (R : Receiver m k) (hR : valid R) (y : Bits (k + m)) :
    (∑ o, kernel R y o) ≤ 1 := by
  induction m with
  | zero =>
    change (∑ o : Unit × Bits k, if o.2 = y then R else 0) ≤ 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hR.2
  | succ m ih =>
    change (Bits (k + m) → ℝ) × (Bits (k + m) → Bool → Receiver m k) at R
    obtain ⟨w, next⟩ := R
    let answer (h : Bits (k + m)) := innerProduct (cons true h) y
    have row (h : Bits (k + m)) (c : Bool) (t : PublicTranscript m k) (d : Bits k) :
        kernel (m := m+1) (k := k) (w,next) y (((h,c),t),d) =
          if c = answer h then w h * kernel (next h c) (Fin.tail y) (t,d) else 0 := by
      simp only [kernel, root_compatibility]
      by_cases hc : c = answer h <;> by_cases ht : lookup t d = Fin.tail y <;>
        simp [answer] at hc <;> simp [answer, hc, ht, weight]
    change (∑ o : (((Bits (k + m) × Bool) × PublicTranscript m k) × Bits k),
      kernel (m := m+1) (k := k) (w,next) y o) ≤ 1
    simp only [Fintype.sum_prod_type, row]
    have split (h : Bits (k+m)) : (∑ c : Bool, ∑ t, ∑ d : Bits k,
        if c = answer h then w h * kernel (next h c) (Fin.tail y) (t,d) else 0) =
        w h * ∑ o, kernel (next h (answer h)) (Fin.tail y) o := by
      rw [Finset.sum_eq_single (answer h)]
      · simp only [ite_true, ← Finset.mul_sum, Fintype.sum_prod_type]
      · intro c _ hc
        simp [hc]
      · simp
    simp only [split]
    exact (Finset.sum_le_sum fun h _ =>
      (mul_le_mul_of_nonneg_left (ih (next h (answer h)) (hR.2.2 h _) _) (hR.1 h)).trans_eq
        (mul_one _)).trans hR.2.1

/-- Actual triangular hashing postprocessing of the prior-view/label array. -/
def output {m k} (R : V → Receiver m k) (p : V × Bits (k+m) → ℝ)
    (z : (V × PublicTranscript m k) × Bits k) : ℝ :=
  weight (R z.1.1) z.1.2 * p (z.1.1, lookup z.1.2 z.2)

omit [Fintype V] in
private theorem output_kernel {m k} (R : V → Receiver m k) (p : V × Bits (k+m) → ℝ)
    (v : V) (t : PublicTranscript m k) (d : Bits k) :
    AdaptiveMask.applyKernel (fun v => kernel (R v)) p (v,(t,d)) = output R p ((v,t),d) := by
  classical
  simp only [AdaptiveMask.applyKernel, output, kernel]
  rw [Finset.sum_eq_single (lookup t d)]
  · simp [mul_comm]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Replace only the private output with uniform bits and keep the actual
completed transcript marginal. Abort mass stays fixed. -/
def replace {C : Type} {k : ℕ} (p : C × Bits k → ℝ) (z : C × Bits k) : ℝ :=
  (∑ d : Bits k, p (z.1,d)) / Fintype.card (Bits k)

theorem replace_constant {C : Type} {k : ℕ} (p : C → ℝ) :
    replace (k := k) (fun z : C × Bits k => p z.1) = fun z => p z.1 := by
  funext z
  simp only [replace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem replace_contracts {C : Type} [Fintype C] {k : ℕ} (p q : C × Bits k → ℝ) :
    MaskHiding.totalVariation (replace p) (replace q) ≤ MaskHiding.totalVariation p q := by
  have asKernel (p : C × Bits k → ℝ) : replace p =
      AdaptiveMask.applyKernel (fun (_ : C) (_ _ : Bits k) => (Fintype.card (Bits k) : ℝ)⁻¹) p := by
    funext z
    simp only [replace, AdaptiveMask.applyKernel, ← Finset.sum_mul, div_eq_mul_inv]
  rw [asKernel p, asKernel q]
  apply AdaptiveMask.kernel_contracts
  · intro c i j
    positivity
  · intro c i
    simp

omit [Fintype V] in
/-- Uniform labels give uniform private outputs conditional on the full view,
including adaptively chosen rows and abort decisions. -/
theorem uniform_fixed {m k} (R : V → Receiver m k) (u : V → ℝ) :
    replace (output R (fun z => u z.1)) = output R (fun z => u z.1) :=
  replace_constant (fun z : V × PublicTranscript m k => weight (R z.1) z.2 * u z.1)

theorem output_contracts {m k} (R : V → Receiver m k) (hR : ∀ v, valid (R v))
    (p q : V × Bits (k+m) → ℝ) :
    MaskHiding.totalVariation (output R p) (output R q) ≤ MaskHiding.totalVariation p q := by
  convert AdaptiveMask.kernel_contracts (fun v => kernel (R v))
    (fun v => kernel_nonneg (R v) (hR v)) (fun v => kernel_mass (R v) (hR v)) p q using 1
  change MaskHiding.totalVariation (output R p) (output R q) =
    MaskHiding.totalVariation (AdaptiveMask.applyKernel (fun v => kernel (R v)) p)
      (AdaptiveMask.applyKernel (fun v => kernel (R v)) q)
  unfold MaskHiding.totalVariation
  simp only [Fintype.sum_prod_type, output_kernel]

private theorem triangle {A : Type} [Fintype A] (p q r : A → ℝ) :
    MaskHiding.totalVariation p r ≤ MaskHiding.totalVariation p q + MaskHiding.totalVariation q r := by
  unfold MaskHiding.totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _) (by norm_num)

/-- Passing extracted labels through the actual triangular round sequence
costs at most twice the label error relative to the real public marginal. -/
theorem distance_to_uniform_le {m k} (R : V → Receiver m k) (hR : ∀ v, valid (R v))
    (p : V × Bits (k+m) → ℝ) (u : V → ℝ) :
    MaskHiding.totalVariation (output R p) (replace (output R p)) ≤
      2 * MaskHiding.totalVariation p (fun z => u z.1) := by
  let q : V × Bits (k+m) → ℝ := fun z => u z.1
  have symm {A : Type} [Fintype A] (p q : A → ℝ) :
      MaskHiding.totalVariation p q = MaskHiding.totalVariation q p := by
    simp only [MaskHiding.totalVariation, abs_sub_comm]
  calc
    _ ≤ MaskHiding.totalVariation (output R p) (output R q) +
        MaskHiding.totalVariation (output R q) (replace (output R p)) := triangle _ _ _
    _ ≤ _ := by
      have second : MaskHiding.totalVariation (output R q) (replace (output R p)) ≤
          MaskHiding.totalVariation p q := by
        rw [← uniform_fixed R u]
        exact (replace_contracts _ _).trans ((output_contracts R hR q p).trans_eq (symm q p))
      exact (add_le_add (output_contracts R hR p q) second).trans_eq (by ring)

/-- The complete extracted-root hiding inequality from the actual preceding
joint law, with the serialized seed and hash value as the IH input. -/
theorem hashing_hides {m k} (hash : S → X → B) (hu : UniformCollisions hash)
    (encoding : (S × B) ≃ Bits (k+m)) (p : V → X → ℝ)
    (R : V → Receiver m k) (hR : ∀ v, valid (R v)) :
    let input : V × Bits (k+m) → ℝ := fun z => label hash (p z.1) (encoding.symm z.2)
    MaskHiding.totalVariation (output R input) (replace (output R input)) ≤
      Real.sqrt (bCount - 1) * ∑ v, sqrtCollision (p v) := by
  dsimp only
  refine (distance_to_uniform_le R hR _ (fun v => (∑ x, p v x) / qCount)).trans ?_
  have htv : MaskHiding.totalVariation (fun z : V × Bits (k+m) => label hash (p z.1) (encoding.symm z.2))
      (fun z => (∑ x, p z.1 x) / qCount) =
      MaskHiding.totalVariation (fun z : V × (S × B) => label hash (p z.1) z.2)
        (fun z => uniform (S := S) (B := B) (p z.1) z.2) := by
    simp only [MaskHiding.totalVariation, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    exact (encoding.symm.sum_comp
      (fun z => |label hash (p v) z - uniform (S := S) (B := B) (p v) z|)).trans
        (Fintype.sum_prod_type _)
  rw [htv]
  exact (mul_le_mul_of_nonneg_left (extraction hash hu p) (by norm_num)).trans_eq (by ring)

/-- The root extraction bound applied to the actual completed interleaved
child transcript and outputs. -/
theorem interleaved_hides {I Y M : Type} [DecidableEq I] [Fintype I] [Fintype Y]
    [Fintype M] [Nonempty M] {s : I → InterleavedHiding.Protocol X Y M} {m k : ℕ}
    (children : InterleavedHiding.Run s) (hc : children.valid) (p : I → X → ℝ) (a : I → ℝ)
    (standalone : ∀ i g, (s i).Attains (p i) g → g ≤ a i)
    (hash : S → (I → Y) → B) (hu : UniformCollisions hash) (encoding : (S × B) ≃ Bits (k+m))
    (R : children.Path → Receiver m k) (hR : ∀ v, valid (R v)) :
    let input : children.Path × Bits (k+m) → ℝ :=
      fun z => label hash (children.joint p z.1) (encoding.symm z.2)
    MaskHiding.totalVariation (output R input) (replace (output R input)) ≤
      Real.sqrt (bCount - 1) * ∏ i, a i := by
  dsimp only
  exact (hashing_hides hash hu encoding (children.joint p) R hR).trans
    (mul_le_mul_of_nonneg_left (children.collision_le_product hc p a standalone) (Real.sqrt_nonneg _))

/-- Splitting an input label by one reply to a fixed row and recursing on
its tail. Back-substitution is the inverse of this split. -/
def slice {m k} (h : Bits (k+m)) (c : Bool) (p : Bits (k+m+1) → ℝ) (z : Bits (k+m)) : ℝ :=
  p (cons (xor c (innerProduct h z)) z)

private def rowEquiv {m k} (h : Bits (k+m)) : Bool × Bits (k+m) ≃ Bits (k+m+1) where
  toFun z := cons (xor z.1 (innerProduct h z.2)) z.2
  invFun z := (innerProduct (cons true h) z, Fin.tail z)
  left_inv := by intro z; simp [innerProduct]
  right_inv := by intro z; simp [innerProduct]

private theorem slice_le {m k} (h : Bits (k+m)) (p : Bits (k+m+1) → ℝ) :
    (∑ c, sqrtCollision (slice h c p)) ≤ Real.sqrt 2 * sqrtCollision p := by
  have squareSum : (∑ c, ∑ z, slice h c p z ^ 2) = ∑ y, p y ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact (rowEquiv h).sum_comp (fun z => p z ^ 2)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Bool)
    (fun _ => 1) (fun c => sqrtCollision (slice h c p))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hcs
  unfold sqrtCollision at *
  simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), squareSum] at hcs
  exact hcs

/-- Weighted collision of the private index given the complete root IH view. -/
def collision {m k} (R : Receiver m k) (p : Bits (k+m) → ℝ) : ℝ :=
  ∑ t : PublicTranscript m k, sqrtCollision (fun d : Bits k => weight R t * p (lookup t d))

/-- The interactive-hashing collision estimate for randomized adaptive
receivers, with abort mass discarded and no fixed receiver tape premise. -/
theorem collision_le {m k} (R : Receiver m k) (hR : valid R) (p : Bits (k+m) → ℝ) :
    collision R p ≤ Real.sqrt ((2 : ℝ) ^ m) * sqrtCollision p := by
  induction m with
  | zero =>
    change (∑ t : Unit, sqrtCollision (fun d : Bits k => R * p d)) ≤
      Real.sqrt ((2 : ℝ) ^ 0) * sqrtCollision p
    simp only [Fintype.sum_unique, pow_zero, Real.sqrt_one, one_mul,
      InterleavedHiding.Run.sqrtCollision_mul _ hR.1]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hR.2
  | succ m ih =>
    obtain ⟨w, next⟩ := R
    have unfoldCollision : collision (m := m+1) (k := k) (w,next) p =
        ∑ h, w h * ∑ c, collision (next h c) (slice h c p) := by
      have per (h : Bits (k+m)) (c : Bool) (t : PublicTranscript m k) :
          sqrtCollision (fun d : Bits k =>
            weight (m := m+1) (k := k) (w,next) ((h,c),t) * p (lookup (m := m+1) (k := k) ((h,c),t) d)) =
            w h * sqrtCollision (fun d : Bits k => weight (next h c) t * slice h c p (lookup t d)) := by
        simp only [weight, lookup, slice, mul_assoc]
        exact InterleavedHiding.Run.sqrtCollision_mul _ (hR.1 h) _
      unfold collision
      change (∑ z : (Bits (k+m) × Bool) × PublicTranscript m k,
        sqrtCollision (fun d : Bits k => weight (m := m+1) (k := k) (w,next) z *
          p (lookup (m := m+1) (k := k) z d))) = _
      simp only [Fintype.sum_prod_type, per, Finset.mul_sum]
    rw [unfoldCollision]
    have step (h : Bits (k+m)) : (∑ c, collision (next h c) (slice h c p)) ≤
        Real.sqrt ((2 : ℝ) ^ (m+1)) * sqrtCollision p := by
      calc
        _ ≤ ∑ c, Real.sqrt ((2 : ℝ) ^ m) * sqrtCollision (slice h c p) :=
          Finset.sum_le_sum fun c _ => ih (next h c) (hR.2.2 h c) (slice h c p)
        _ ≤ _ := by
          rw [← Finset.mul_sum, pow_succ, Real.sqrt_mul (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left (slice_le h p) (Real.sqrt_nonneg _)
    refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (step h) (hR.1 h)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hR.2.1

/-- The weak hiding bound at an internal node, including fresh label
extraction and the actual adaptive interactive hashing. -/
theorem node_collision_le {m k} (hash : S → X → B) (hu : UniformCollisions hash)
    (encoding : (S × B) ≃ Bits (k+m)) (p : V → X → ℝ) (hp : ∀ v x, 0 ≤ p v x)
    (mass : ∑ v, ∑ x, p v x ≤ 1) (slack : (∑ v, sqrtCollision (p v)) ≤ (Real.sqrt (8*bCount))⁻¹)
    (R : V → Receiver m k) (hR : ∀ v, valid (R v)) :
    (∑ v, collision (R v) (fun y => label hash (p v) (encoding.symm y))) ≤
      Real.sqrt 2 / Real.sqrt ((2 : ℝ) ^ k) := by
  have normEncoding (v : V) : sqrtCollision (fun y => label hash (p v) (encoding.symm y)) =
      sqrtCollision (label hash (p v)) := by
    unfold sqrtCollision
    exact congrArg Real.sqrt (encoding.symm.sum_comp (fun z => label hash (p v) z ^ 2))
  calc
    _ ≤ ∑ v, Real.sqrt ((2 : ℝ) ^ m) * sqrtCollision (label hash (p v)) := by
      exact Finset.sum_le_sum fun v _ => (collision_le (R v) (hR v) _).trans_eq
        (congrArg (Real.sqrt ((2 : ℝ) ^ m) * ·) (normEncoding v))
    _ ≤ Real.sqrt ((2 : ℝ) ^ m) * (Real.sqrt 2 / Real.sqrt qCount) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (label_collision_le_of_slack hash hu p hp mass slack)
        (Real.sqrt_nonneg _)
    _ = _ := by
      have card : qCount = (2 : ℝ) ^ (k+m) := by
        rw [Fintype.card_congr encoding]
        simp
      rw [card, pow_add, Real.sqrt_mul (by positivity)]
      field_simp

end Root

end

end OwfCommit.SeededTreeHiding
