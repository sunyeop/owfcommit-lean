import OwfCommit.Model.PostQuantumOWF
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Hiding a bit with a two-universal mask

For a uniform private input, bound the statistical distance between the packets for the two
bits. Even with the seed and a function value revealed, the affine mask gives a bound of
`2^(-g/2)` when the input is `g` bits longer than that value.
-/
namespace OwfCommit.MaskHiding

open scoped BigOperators

variable {X Y Seed : Type*} [Fintype X] [Fintype Seed] [DecidableEq Y]

/-- Every distinct pair collides on at most half of the equally likely seeds. -/
def TwoUniversal (hash : Seed → X → Bool) : Prop :=
  ∀ x x', x ≠ x' →
    2 * (∑ s, if hash s x = hash s x' then (1 : ℝ) else 0) ≤ Fintype.card Seed

/-- Total variation for two probability mass functions on a finite type. -/
noncomputable def totalVariation {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (∑ z, |p z - q z|) / 2

private def fiber (H : X → Y) (y : Y) : Finset X :=
  Finset.univ.filter fun x => H x = y

private noncomputable def sampleCount (X Seed : Type*) [Fintype X] [Fintype Seed] : ℝ :=
  (Fintype.card X : ℝ) * Fintype.card Seed

/-- The law of the compressed image, the uniformly sampled seed, and the masked bit. -/
noncomputable def law (H : X → Y) (hash : Seed → X → Bool) (b : Bool)
    (z : Y × Seed × Bool) : ℝ :=
  (∑ x ∈ fiber H z.1, if b.xor (hash z.2.1 x) = z.2.2 then (1 : ℝ) else 0) /
    sampleCount X Seed

private def sign (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def imbalance (H : X → Y) (hash : Seed → X → Bool) (y : Y)
    (s : Seed) : ℝ := ∑ x ∈ fiber H y, sign (hash s x)

private theorem sum_card_fiber [Fintype Y] (H : X → Y) :
    (∑ y, ((fiber H y).card : ℝ)) = Fintype.card X := by
  calc
    _ = ∑ y, ∑ x, if H x = y then (1 : ℝ) else 0 := by
      simp [fiber]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem law_nonneg (H : X → Y) (hash : Seed → X → Bool) (b : Bool) (z : Y × Seed × Bool) :
    0 ≤ law H hash b z := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => by split <;> norm_num
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_law [Fintype Y] [Nonempty X] [Nonempty Seed] (H : X → Y) (hash : Seed → X → Bool)
    (b : Bool) : ∑ z, law H hash b z = 1 := by
  unfold law
  simp only [Fintype.sum_prod_type, ← Finset.sum_div]
  have h (y : Y) (s : Seed) :
      (∑ c : Bool, ∑ x ∈ fiber H y, if b.xor (hash s x) = c then (1 : ℝ) else 0) =
        (fiber H y).card := by
    rw [Finset.sum_comm]
    have hc (c : Bool) : (∑ a : Bool, if c = a then (1 : ℝ) else 0) = 1 := by
      cases c <;> simp
    simp only [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_card_fiber]
  exact (div_eq_one_iff_eq (by unfold sampleCount; positivity)).2 (mul_comm _ _)

private theorem law_sub (H : X → Y) (hash : Seed → X → Bool) (y : Y) (s : Seed) (c : Bool) :
    law H hash false (y, s, c) - law H hash true (y, s, c) =
      (sign c * imbalance H hash y s) / sampleCount X Seed := by
  simp only [law, imbalance, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  cases c <;> cases hash s x <;> norm_num [sign]

private theorem totalVariation_eq [Fintype Y] (H : X → Y) (hash : Seed → X → Bool) :
    totalVariation (law H hash false) (law H hash true) =
      (∑ y, ∑ s, |imbalance H hash y s|) / sampleCount X Seed := by
  have h (y : Y) (s : Seed) : (∑ c : Bool, |law H hash false (y, s, c) -
      law H hash true (y, s, c)|) = (2 * |imbalance H hash y s|) / sampleCount X Seed := by
    have hcount : 0 ≤ sampleCount X Seed := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [law_sub, Fintype.sum_bool, show sign false = 1 from rfl,
      show sign true = -1 from rfl, one_mul, neg_mul, abs_div, abs_neg,
      abs_of_nonneg hcount]
    ring
  simp only [totalVariation, Fintype.sum_prod_type, h, ← Finset.sum_div, ← Finset.mul_sum]
  ring

private theorem sign_mul_sign (a b : Bool) :
    sign a * sign b = 2 * (if a = b then (1 : ℝ) else 0) - 1 := by
  cases a <;> cases b <;> norm_num [sign]

omit [Fintype X] in
private theorem seed_correlation_le [DecidableEq X] {hash : Seed → X → Bool} (hu : TwoUniversal hash)
    (x x' : X) : (∑ s, sign (hash s x) * sign (hash s x')) ≤
      if x = x' then (Fintype.card Seed : ℝ) else 0 := by
  by_cases h : x = x'
  · subst x'
    have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
    simp [hs]
  · simp only [h, ite_false, sign_mul_sign, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr (hu x x' h)

private theorem fiber_secondMoment (H : X → Y) {hash : Seed → X → Bool}
    (hu : TwoUniversal hash) (y : Y) :
    (∑ s, (imbalance H hash y s) ^ 2) ≤ (fiber H y).card * (Fintype.card Seed : ℝ) := by
  classical
  calc
    _ = ∑ x ∈ fiber H y, ∑ x' ∈ fiber H y, ∑ s, sign (hash s x) * sign (hash s x') := by
      simp only [imbalance, pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ x ∈ fiber H y, ∑ x' ∈ fiber H y,
        if x = x' then (Fintype.card Seed : ℝ) else 0 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => seed_correlation_le hu _ _
    _ = _ := by
      have h (x : X) (hx : x ∈ fiber H y) : (∑ x' ∈ fiber H y,
          if x = x' then (Fintype.card Seed : ℝ) else 0) = Fintype.card Seed := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · exact fun hn => (hn hx).elim
      rw [Finset.sum_congr rfl h]
      simp [nsmul_eq_mul]

/-- Uniform sampling and a two-universal one-bit mask hide the committed bit by the
square root of the ratio of the output and input cardinalities for every fixed hash. -/
theorem totalVariation_law_le [Fintype Y] [Nonempty X] [Nonempty Seed] (H : X → Y)
    {hash : Seed → X → Bool} (hu : TwoUniversal hash) :
    totalVariation (law H hash false) (law H hash true) ≤
      Real.sqrt ((Fintype.card Y : ℝ) / Fintype.card X) := by
  rw [totalVariation_eq]
  have hcount : 0 < sampleCount X Seed := by unfold sampleCount; positivity
  have hmoment : (∑ y, ∑ s, (imbalance H hash y s) ^ 2) ≤ sampleCount X Seed := by
    calc
      _ ≤ ∑ y, ((fiber H y).card : ℝ) * Fintype.card Seed :=
        Finset.sum_le_sum fun y _ => fiber_secondMoment H hu y
      _ = _ := by rw [← Finset.sum_mul, sum_card_fiber]; rfl
  have hc := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Y × Seed)))
    (f := fun ys => |imbalance H hash ys.1 ys.2|)
  simp only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, sq_abs] at hc
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hcount 2)).2
  refine hc.trans ((mul_le_mul_of_nonneg_left hmoment (by positivity)).trans_eq ?_)
  unfold sampleCount
  have hx : (Fintype.card X : ℝ) ≠ 0 := by positivity
  field_simp

/-- An independent public key with an arbitrary finite probability law. -/
noncomputable def keyedLaw {Key : Type*} (q : Key → ℝ) (H : Key → X → Y)
    (hash : Seed → X → Bool) (b : Bool) (z : Key × (Y × Seed × Bool)) : ℝ :=
  q z.1 * law (H z.1) hash b z.2

theorem keyedLaw_nonneg {Key : Type*} (q : Key → ℝ) (hq : ∀ k, 0 ≤ q k)
    (H : Key → X → Y) (hash : Seed → X → Bool) (b : Bool) (z : Key × (Y × Seed × Bool)) :
    0 ≤ keyedLaw q H hash b z := mul_nonneg (hq z.1) (law_nonneg (H z.1) hash b z.2)

theorem sum_keyedLaw {Key : Type*} [Fintype Key] [Fintype Y] [Nonempty X] [Nonempty Seed]
    (q : Key → ℝ) (hsum : ∑ k, q k = 1) (H : Key → X → Y) (hash : Seed → X → Bool)
    (b : Bool) : ∑ z, keyedLaw q H hash b z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [keyedLaw, ← Finset.mul_sum, sum_law, mul_one, hsum]

theorem totalVariation_keyedLaw_le {Key : Type*} [Fintype Key] [Fintype Y]
    [Nonempty X] [Nonempty Seed] (q : Key → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hsum : ∑ k, q k = 1) (H : Key → X → Y) {hash : Seed → X → Bool}
    (hu : TwoUniversal hash) :
    totalVariation (keyedLaw q H hash false) (keyedLaw q H hash true) ≤
      Real.sqrt ((Fintype.card Y : ℝ) / Fintype.card X) := by
  calc
    _ = ∑ k, q k * totalVariation (law (H k) hash false) (law (H k) hash true) := by
      unfold totalVariation
      rw [Fintype.sum_prod_type, Finset.sum_div]
      simp only [keyedLaw, ← mul_sub, abs_mul, abs_of_nonneg (hq _), ← Finset.mul_sum,
        ← mul_div_assoc]
    _ ≤ ∑ k, q k * Real.sqrt ((Fintype.card Y : ℝ) / Fintype.card X) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (totalVariation_law_le (H k) hu) (hq k)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Express the cardinality-ratio bound for bit strings in terms of a compression gap. -/
theorem sqrt_card_bits_eq_exp {input output gap : ℕ} (hgap : input = output + gap) :
    Real.sqrt ((Fintype.card (Bits output) : ℝ) / Fintype.card (Bits input)) =
      Real.exp (-(Real.log 2 / 2) * gap) := by
  have hn (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp
  simp only [hn, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hgap]
  push_cast
  congr 1
  ring

private def bitResidue (b : Bool) : ZMod 2 := if b then 1 else 0

private def innerProduct {n : ℕ} (s x : Bits n) : ZMod 2 :=
  ∑ i, bitResidue (s i) * bitResidue (x i)

/-- Compute the inner product of the seed and input over the two-element field. -/
def innerProductMask {n : ℕ} (s x : Bits n) : Bool := decide (innerProduct s x = 1)

private def flipCoordinate {n : ℕ} (j : Fin n) : Bits n ≃ Bits n :=
  let flip (s : Bits n) := Function.update s j (!(s j))
  have hf : Function.Involutive flip := by
    intro s
    funext i
    by_cases h : i = j
    · subst i
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  ⟨flip, flip, hf, hf⟩

private theorem flipCoordinate_collision {n : ℕ} (x x' : Bits n) (j : Fin n)
    (hj : x j ≠ x' j) (s : Bits n) :
    innerProductMask (flipCoordinate j s) x = innerProductMask (flipCoordinate j s) x' ↔
      innerProductMask s x ≠ innerProductMask s x' := by
  let terms (r u : Bits n) (i : Fin n) := bitResidue (r i) * bitResidue (u i)
  have hsplit (r u : Bits n) : innerProduct r u =
      (∑ i ∈ Finset.univ.erase j, terms r u i) + terms r u j :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have hsame (u : Bits n) : (∑ i ∈ Finset.univ.erase j, terms (flipCoordinate j s) u i) =
      ∑ i ∈ Finset.univ.erase j, terms s u i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [terms, flipCoordinate, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have htoggle : innerProduct (flipCoordinate j s) x - innerProduct (flipCoordinate j s) x' =
      innerProduct s x - innerProduct s x' + 1 := by
    rw [hsplit (flipCoordinate j s) x, hsplit (flipCoordinate j s) x', hsame x, hsame x',
      hsplit s x, hsplit s x']
    have hcoord : (flipCoordinate j s) j = !(s j) := Function.update_self _ _ _
    simp only [terms, hcoord]
    have hbit : ∀ a b c : Bool, b ≠ c →
        (bitResidue (!a) - bitResidue a) * (bitResidue b - bitResidue c) = 1 := by decide
    have h : (bitResidue (!(s j)) - bitResidue (s j)) *
        (bitResidue (x j) - bitResidue (x' j)) = 1 := hbit (s j) (x j) (x' j) hj
    rw [← h]
    ring
  have heq : ∀ a b : ZMod 2, ((decide (a = 1) : Bool) = decide (b = 1)) ↔ a = b := by decide
  have hzero : ∀ a : ZMod 2, a + 1 = 0 ↔ a ≠ 0 := by decide
  simp only [ne_eq, innerProductMask, heq]
  calc
    _ ↔ innerProduct (flipCoordinate j s) x - innerProduct (flipCoordinate j s) x' = 0 :=
      sub_eq_zero.symm
    _ ↔ innerProduct s x - innerProduct s x' ≠ 0 := by rw [htoggle, hzero]
    _ ↔ _ := not_congr sub_eq_zero

private theorem innerProductMask_twice_collisions {n : ℕ} (x x' : Bits n) (hne : x ≠ x') :
    2 * (∑ s : Bits n, if innerProductMask s x = innerProductMask s x' then (1 : ℝ) else 0) =
      Fintype.card (Bits n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let C (s : Bits n) : ℝ := if innerProductMask s x = innerProductMask s x' then 1 else 0
  have hflip (s : Bits n) : C (flipCoordinate j s) = 1 - C s := by
    change (if innerProductMask (flipCoordinate j s) x = innerProductMask (flipCoordinate j s) x'
      then 1 else 0) = 1 - C s
    rw [if_congr (flipCoordinate_collision x x' j hj s) rfl rfl]
    by_cases he : innerProductMask s x = innerProductMask s x' <;> simp [C, he]
  change 2 * (∑ s, C s) = _
  calc
    _ = (∑ s, C s) + ∑ s, C (flipCoordinate j s) := by
      rw [(flipCoordinate j).sum_comp C, two_mul]
    _ = _ := by simp [hflip, Finset.sum_sub_distrib]

theorem innerProductMask_twoUniversal (n : ℕ) : TwoUniversal (innerProductMask (n := n)) :=
  fun x x' hne => (innerProductMask_twice_collisions x x' hne).le

/-- Adding an independent seed bit gives the affine one-bit hash family. -/
def affineMask {n : ℕ} (seed : Bits n × Bool) (x : Bits n) : Bool :=
  seed.2.xor (innerProductMask seed.1 x)

theorem affineMask_twoUniversal (n : ℕ) : TwoUniversal (affineMask (n := n)) := by
  intro x x' hne
  have h (a b c : Bool) : a.xor b = a.xor c ↔ b = c := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [affineMask, h, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod,
    Nat.cast_mul, Fintype.card_bool, Nat.cast_ofNat, ← two_mul, ← Finset.mul_sum]
  rw [innerProductMask_twice_collisions x x' hne, mul_comm]

/-- Hiding for the explicit affine mask, at the exact exponential rate of the compression gap. -/
theorem totalVariation_affineMask_le {input output gap : ℕ} (hgap : input = output + gap)
    (H : Bits input → Bits output) :
    totalVariation (law H affineMask false) (law H affineMask true) ≤
      Real.exp (-(Real.log 2 / 2) * gap) := by
  simpa only [sqrt_card_bits_eq_exp hgap] using totalVariation_law_le H (affineMask_twoUniversal input)

/-- Send the hash image, a fresh masking seed and the masked bit for a fixed
    private input. Averaging this conditional law gives the public packet law. -/
noncomputable def packetGiven [Nonempty Seed] (H : X → Y) (hash : Seed → X → Bool)
    (b : Bool) (x : X) (z : Y × Seed × Bool) : ℝ :=
  if H x = z.1 ∧ b.xor (hash z.2.1 x) = z.2.2 then (Fintype.card Seed : ℝ)⁻¹ else 0

omit [Fintype X] in
theorem packetGiven_nonneg [Nonempty Seed] (H : X → Y) (hash : Seed → X → Bool)
    (b : Bool) (x : X) (z : Y × Seed × Bool) : 0 ≤ packetGiven H hash b x z := by
  unfold packetGiven
  split <;> positivity

omit [Fintype X] in
theorem packetGiven_total [Fintype Y] [Nonempty Seed] (H : X → Y) (hash : Seed → X → Bool)
    (b : Bool) (x : X) : ∑ z, packetGiven H hash b x z = 1 := by
  classical
  simp only [packetGiven,Fintype.sum_prod_type,ite_and]
  have casesBit (s : Seed) : ¬ b = hash s x ∨ b = hash s x := (Classical.em _).symm
  simp [Finset.sum_ite_eq,casesBit]

theorem packetGiven_average [Nonempty X] [Nonempty Seed] (H : X → Y) (hash : Seed → X → Bool)
    (b : Bool) (z : Y × Seed × Bool) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x, packetGiven H hash b x z = law H hash b z := by
  classical
  have h (x : X) : packetGiven H hash b x z =
      (Fintype.card Seed : ℝ)⁻¹ *
        (if H x = z.1 then (if b.xor (hash z.2.1 x) = z.2.2 then 1 else 0) else 0) := by
    unfold packetGiven
    split_ifs <;> simp_all
  simp only [h,← Finset.mul_sum,law,sampleCount,fiber,Finset.sum_filter]
  field_simp

end OwfCommit.MaskHiding
