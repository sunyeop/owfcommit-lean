import OwfCommit.Trees.SeededTreeHiding
import OwfCommit.Trees.TreeArgument
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quantitative root hiding

The two public root widths use their actual floor and ceiling rules. The
conditioning step keeps the original probability of each membership pattern.
-/

namespace OwfCommit.NativeRootHiding

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
open TwoPhaseCommitment

noncomputable section

def beta (N : ℕ) (p δ : ℝ) : ℕ := ⌊(N : ℝ) * (p - δ / 2)⌋₊

def firstThreshold (N : ℕ) (p δ : ℝ) : ℕ := ⌈(p - δ / 8) * (N : ℝ)⌉₊

def secondThreshold (N : ℕ) (p δ : ℝ) : ℕ := ⌈(1 - p + 7 * δ / 8) * (N : ℝ)⌉₊

def firstWidth (N k : ℕ) (p δ : ℝ) : ℕ := ⌊(beta N p δ + δ * N / 3) * k⌋₊

def secondWidth (N k : ℕ) (p δ : ℝ) : ℕ := ⌊((N - beta N p δ : ℕ) + δ * N / 3) * k⌋₊

private theorem delta_pos {k : ℕ} {δ : ℝ} (h : (120 : ℝ) ≤ δ * k) : 0 < δ := by
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg k)]

private theorem k_pos {k : ℕ} {δ : ℝ} (h : (120 : ℝ) ≤ δ * k) : 0 < k := by
  by_contra! hn
  have : k = 0 := by omega
  norm_num [this] at h

theorem beta_le {N : ℕ} {p δ : ℝ} (hp : p ≤ 1) (hδ : 0 ≤ δ) : beta N p δ ≤ N := by
  apply Nat.floor_le_of_le
  exact (mul_le_mul_of_nonneg_left (show p - δ / 2 ≤ 1 by linarith) (Nat.cast_nonneg N)).trans_eq
    (mul_one _)

theorem first_slack {N k : ℕ} {p δ : ℝ} (_hkN : k ≤ N) (hδp : δ ≤ p)
    (hp : p ≤ 1) (hδk : (120 : ℝ) ≤ δ * k) :
    firstWidth N k p δ + 3 * N ≤ firstThreshold N p δ * (k - 1) := by
  have hδ := (delta_pos hδk).le
  have hM : 0 ≤ (N : ℝ) * (p - δ / 2) := mul_nonneg (Nat.cast_nonneg N) (by linarith)
  have hb := Nat.floor_le hM
  have hγ := Nat.le_ceil ((p - δ / 8) * (N : ℝ))
  have hα : (firstWidth N k p δ : ℝ) ≤ (beta N p δ + δ * N / 3) * k :=
    Nat.floor_le (by positivity)
  have hb' := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) k)
  have hγ' := mul_le_mul_of_nonneg_right hγ (show 0 ≤ (k : ℝ) - 1 by
    exact sub_nonneg.mpr (by exact_mod_cast k_pos hδk))
  have hsmall := mul_le_mul_of_nonneg_right (show p - δ / 8 ≤ 1 by linarith)
    (Nat.cast_nonneg (α := ℝ) N)
  have hlarge := mul_le_mul_of_nonneg_right hδk (Nat.cast_nonneg (α := ℝ) N)
  change (beta N p δ : ℝ) * k ≤ _ at hb'
  change _ ≤ (firstThreshold N p δ : ℝ) * ((k : ℝ) - 1) at hγ'
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) (k_pos hδk))
  have h : (firstWidth N k p δ : ℝ) + 3 * N ≤
      (firstThreshold N p δ : ℝ) * ((k : ℝ) - 1) := by
    nlinarith only [hα, hb', hγ', hsmall, hlarge]
  rw [← hcast] at h
  exact_mod_cast h

theorem second_slack {N k : ℕ} {p δ : ℝ} (hkN : k ≤ N) (hδp : δ ≤ p)
    (hp : p ≤ 1) (hδk : (120 : ℝ) ≤ δ * k) :
    secondWidth N k p δ + 3 * N ≤ secondThreshold N p δ * (k - 1) := by
  have hδ := (delta_pos hδk).le
  have hb := Nat.lt_floor_add_one ((N : ℝ) * (p - δ / 2))
  have hγ := Nat.le_ceil ((1 - p + 7 * δ / 8) * (N : ℝ))
  have hα : (secondWidth N k p δ : ℝ) ≤ ((N - beta N p δ : ℕ) + δ * N / 3) * k :=
    Nat.floor_le (by positivity)
  have hβcast : ((N - beta N p δ : ℕ) : ℝ) = (N : ℝ) - beta N p δ :=
    Nat.cast_sub (beta_le hp hδ)
  rw [hβcast] at hα
  have hb' := mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α := ℝ) k)
  have hγ' := mul_le_mul_of_nonneg_right hγ (show 0 ≤ (k : ℝ) - 1 by
    exact sub_nonneg.mpr (by exact_mod_cast k_pos hδk))
  have hsmall := mul_le_mul_of_nonneg_right (show 1 - p + 7 * δ / 8 ≤ 1 by linarith)
    (Nat.cast_nonneg (α := ℝ) N)
  have hlarge := mul_le_mul_of_nonneg_right hδk (Nat.cast_nonneg (α := ℝ) N)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  change _ ≤ ((beta N p δ : ℝ) + 1) * k at hb'
  change _ ≤ (secondThreshold N p δ : ℝ) * ((k : ℝ) - 1) at hγ'
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) (k_pos hδk))
  have h : (secondWidth N k p δ : ℝ) + 3 * N ≤
      (secondThreshold N p δ : ℝ) * ((k : ℝ) - 1) := by
    nlinarith only [hα, hb', hγ', hsmall, hlarge, hkN']
  rw [← hcast] at h
  exact_mod_cast h

/-- The independent membership pattern of the honest children. -/
def patternMeasure (N : ℕ) (p : Set.Icc (0 : ℝ) 1) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)

instance (N : ℕ) (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (patternMeasure N p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)))

def successes {N : ℕ} (pattern : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i => pattern i = true).card

def badError (N : ℕ) (δ : ℝ) : ℝ := Real.exp (-(δ ^ 2 / 32) * N)

def entropyError (N : ℕ) : ℝ := Real.exp (-(3 * Real.log 2 / 2) * N)

private def mark (b : Bool) : ℝ := if b then 1 else 0

private theorem mark_sum {N : ℕ} (pattern : Fin N → Bool) :
    (∑ i, mark (pattern i)) = successes pattern := by
  simp [successes, ← Finset.sum_boole, mark]

/-- Hoeffding on the actual product of honest membership coins. -/
theorem lower_tail {N γ : ℕ} (hN : 0 < N) (p : Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hγ : γ ≤ ⌈((p : ℝ) - δ / 8) * (N : ℝ)⌉₊) :
    (patternMeasure N p).real {pattern | successes pattern < γ} ≤ badError N δ := by
  let X (i : Fin N) (pattern : Fin N → Bool) : ℝ := (p : ℝ) - mark (pattern i)
  have hInd : iIndepFun X (patternMeasure N p) :=
    iIndepFun_pi (X := fun _ : Fin N => fun b : Bool => (p : ℝ) - mark b)
      (fun _ => Measurable.aemeasurable Measurable.of_discrete)
  have hMean (i : Fin N) :
      (∫ pattern, X i pattern ∂patternMeasure N p) = 0 := by
    unfold X patternMeasure
    rw [integral_comp_eval (μ := fun _ : Fin N => bernoulliMeasure true false p)
      (i := i) (f := fun b : Bool => (p : ℝ) - mark b) Measurable.of_discrete.aestronglyMeasurable,
      integral_bernoulliMeasure]
    simp [mark]
    ring
  have hSub (i : Fin N) (_ : i ∈ (Finset.univ : Finset (Fin N))) :
      HasSubgaussianMGF (X i) (1 / 4) (patternMeasure N p) := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := patternMeasure N p) (X := X i) (a := (p : ℝ) - 1) (b := p)
      ((Measurable.of_discrete (f := fun b : Bool => (p : ℝ) - mark b)).comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ (fun pattern => by
        cases h : pattern i <;> simp [X, mark, h])) (hMean i)
    convert h using 1
    norm_num [show (p : ℝ) - ((p : ℝ) - 1) = 1 by ring]
  have hε : 0 ≤ δ * N / 8 := by positivity
  have tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hInd hSub hε
  have incl : {pattern | successes pattern < γ} ⊆
      {pattern | δ * N / 8 ≤ ∑ i, X i pattern} := by
    intro pattern h
    have hs := Nat.lt_ceil.mp ((show successes pattern < γ from h).trans_le hγ)
    simp only [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, mark_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [hs]
  refine (measureReal_mono incl).trans (tail.trans_eq ?_)
  rw [badError]
  congr 1
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

theorem first_bad {N : ℕ} (hN : 0 < N) (p : Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (patternMeasure N p).real {pattern | successes pattern < firstThreshold N p δ} ≤
      badError N δ :=
  lower_tail hN p hδ le_rfl

theorem second_bad {N : ℕ} (hN : 0 < N) (p : ℝ) (r : Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hr : 1 - p + δ ≤ (r : ℝ)) :
    (patternMeasure N r).real {pattern | successes pattern < secondThreshold N p δ} ≤
      badError N δ := by
  apply lower_tail hN r hδ
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
/-- Original unconditional mass of an individual membership pattern. -/
def patternWeight {N : ℕ} (p : Set.Icc (0 : ℝ) 1) (b : Fin N → Bool) : ℝ :=
  (patternMeasure N p).real {b}

theorem patternWeight_nonneg {N : ℕ} (p : Set.Icc (0 : ℝ) 1) (b : Fin N → Bool) :
    0 ≤ patternWeight p b :=
  ENNReal.toReal_nonneg

theorem patternWeight_sum {N : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (s : Finset (Fin N → Bool)) : (∑ b ∈ s, patternWeight p b) = (patternMeasure N p).real s := by
  classical
  exact sum_measureReal_preimage_singleton (μ := patternMeasure N p) (f := id) s
    (fun b _ => MeasurableSet.singleton b)

private theorem sum_patternWeight {N : ℕ} (p : Set.Icc (0 : ℝ) 1) :
    (∑ b, patternWeight (N := N) p b) = 1 := by
  simpa using patternWeight_sum p Finset.univ

/-- The selected children use the weak collision bound; the others have
only their probability-mass bound. -/
def childBudget {N : ℕ} (k : ℕ) (pattern : Fin N → Bool) (i : Fin N) : ℝ :=
  if pattern i then (Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ else 1

private theorem prod_childBudget {N : ℕ} (k : ℕ) (pattern : Fin N → Bool) :
    (∏ i, childBudget k pattern i) =
      (Real.sqrt ((2 : ℝ) ^ (successes pattern * (k - 1))))⁻¹ := by
  classical
  have sqrt_power (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih]
  simp only [childBudget, ← Finset.prod_filter, Finset.prod_const, successes, inv_pow,
    Nat.mul_comm (Finset.univ.filter fun i => pattern i = true).card (k - 1)]
  rw [pow_mul, ← sqrt_power ((2 : ℝ) ^ (k - 1)) (by positivity)]

private theorem numerical_budget {N k α γ : ℕ} {pattern : Fin N → Bool}
    (hslack : α + 3 * N ≤ γ * (k - 1)) (hgood : γ ≤ successes pattern) :
    Real.sqrt ((2 : ℝ) ^ α - 1) * (∏ i, childBudget k pattern i) ≤ entropyError N := by
  rw [prod_childBudget, ← div_eq_mul_inv]
  have hpow : (2 : ℝ) ^ (α + 3 * N) ≤ 2 ^ (successes pattern * (k - 1)) :=
    pow_le_pow_right₀ (by norm_num) (hslack.trans (Nat.mul_le_mul_right _ hgood))
  have hroot := Real.sqrt_le_sqrt hpow
  rw [pow_add, Real.sqrt_mul (by positivity)] at hroot
  have e : entropyError N = (Real.sqrt ((2 : ℝ) ^ (3 * N)))⁻¹ := by
    rw [entropyError, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), ← Real.exp_neg,
      Real.log_pow]
    push_cast
    congr 1
    ring
  rw [e, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ zero_le_one))
    (Real.sqrt_nonneg _)).trans hroot

open SeededTreeHiding

/-- Conditionally run the same interleaved children and adaptive root receiver
on any fixed membership pattern. -/
def rootLaw {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype S] {N α m k : ℕ} {s : Fin N → InterleavedHiding.Protocol X Y M}
    (children : InterleavedHiding.Run s) (p : Fin N → X → ℝ)
    (hash : S → (Fin N → Y) → Bits α) (encoding : (S × Bits α) ≃ Bits (k+m))
    (R : children.Path → Root.Receiver m k) :
    (children.Path × InteractiveHashing.PublicTranscript m k) × Bits k → ℝ :=
  Root.output R (fun z => label hash (children.joint p z.1) (encoding.symm z.2))

theorem good_rootLaw {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype S] [Nonempty S] {N α m k childWidth γ : ℕ}
    {s : Fin N → InterleavedHiding.Protocol X Y M}
    (children : InterleavedHiding.Run s) (hc : children.valid) (p : Fin N → X → ℝ)
    (hash : S → (Fin N → Y) → Bits α) (hu : UniformCollisions hash)
    (encoding : (S × Bits α) ≃ Bits (k+m))
    (R : children.Path → Root.Receiver m k) (hR : ∀ v, Root.valid (R v))
    (pattern : Fin N → Bool) (hgood : γ ≤ successes pattern)
    (hslack : α + 3 * N ≤ γ * (childWidth - 1))
    (standalone : ∀ i g, (s i).Attains (p i) g → g ≤ childBudget childWidth pattern i) :
    MaskHiding.totalVariation (rootLaw children p hash encoding R)
      (Root.replace (rootLaw children p hash encoding R)) ≤ entropyError N := by
  have h := Root.interleaved_hides children hc p (childBudget childWidth pattern)
    standalone hash hu encoding R hR
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat] at h
  exact h.trans (numerical_budget hslack hgood)

private def mixture {Θ A : Type} [Fintype Θ] (w : Θ → ℝ) (law : Θ → A → ℝ) (a : A) : ℝ :=
  ∑ θ, w θ * law θ a

private theorem replace_mixture {Θ C : Type} [Fintype Θ] {k : ℕ}
    (w : Θ → ℝ) (law : Θ → C × Bits k → ℝ) :
    Root.replace (mixture w law) = mixture w (fun θ => Root.replace (law θ)) := by
  funext z
  unfold Root.replace mixture
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [Finset.mul_sum, Finset.sum_div, mul_div_assoc]

private theorem tv_mixture {Θ A : Type} [Fintype Θ] [Fintype A]
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (p q : Θ → A → ℝ) :
    MaskHiding.totalVariation (mixture w p) (mixture w q) ≤
      ∑ θ, w θ * MaskHiding.totalVariation (p θ) (q θ) := by
  unfold MaskHiding.totalVariation mixture
  simp only [← Finset.sum_sub_distrib, ← mul_sub, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs (fun θ => w θ * (p θ a - q θ a)) _).trans_eq
      (Finset.sum_congr rfl fun θ _ => by rw [abs_mul, abs_of_nonneg (hw θ)])

private theorem tv_replace_le_mass {C : Type} [Fintype C] {k : ℕ} (law : C × Bits k → ℝ)
    (hn : ∀ a, 0 ≤ law a) :
    MaskHiding.totalVariation law (Root.replace law) ≤ ∑ a, law a := by
  have hn' (a : C × Bits k) : 0 ≤ Root.replace law a := by
    exact div_nonneg (Finset.sum_nonneg fun d _ => hn (a.1, d)) (Nat.cast_nonneg _)
  have mass : (∑ a, Root.replace law a) = ∑ a, law a := by
    simp only [Fintype.sum_prod_type, Root.replace, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun c _ => mul_div_cancel₀ _ (by positivity)
  unfold MaskHiding.totalVariation
  calc
    _ ≤ (∑ a, (law a + Root.replace law a)) / 2 := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => by
        simpa [sub_eq_add_neg, abs_of_nonneg (hn a), abs_of_nonneg (hn' a)] using abs_add_le (law a) (-Root.replace law a))
        (by norm_num)
    _ = _ := by rw [Finset.sum_add_distrib, mass]; ring

/-- Recombine original good and bad pattern mass. The public marginal in
the ideal experiment is the real completed marginal. -/
theorem mix_hides {C : Type} [Fintype C] {N γ k : ℕ}
    (coin : Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (bad : (patternMeasure N coin).real {pattern | successes pattern < γ} ≤ badError N δ)
    (component : (Fin N → Bool) → C × Bits k → ℝ)
    (hn : ∀ b a, 0 ≤ component b a) (hm : ∀ b, (∑ a, component b a) ≤ 1)
    (hg : ∀ b, γ ≤ successes b →
      MaskHiding.totalVariation (component b) (Root.replace (component b)) ≤ entropyError N) :
    let law := fun a => ∑ b, patternWeight coin b * component b a
    MaskHiding.totalVariation law (Root.replace law) ≤ badError N δ + entropyError N := by
  classical
  change MaskHiding.totalVariation (mixture _ _) (Root.replace (mixture _ _)) ≤ _
  rw [replace_mixture]
  refine (tv_mixture _ (patternWeight_nonneg coin) _ _).trans ?_
  have ha (b : Fin N → Bool) : MaskHiding.totalVariation (component b) (Root.replace (component b)) ≤
      (if successes b < γ then 1 else 0) + entropyError N := by
    split_ifs with h
    · exact (tv_replace_le_mass _ (hn b)).trans ((hm b).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _)))
    · simpa using hg b (Nat.le_of_not_gt h)
  refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ha b)
    (patternWeight_nonneg coin b)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_patternWeight, one_mul]
  apply add_le_add_left
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [patternWeight_sum]
  convert bad using 2
  ext b
  simp

theorem treeErrorReal_eq (F : NativeTargetHash.Family) (n : ℕ) :
    TreeArgument.treeErrorReal F n =
      badError (F.targetHashGame.width n) (1 / 14) + entropyError (F.targetHashGame.width n) := by
  simp [TreeArgument.treeErrorReal, treeHidingError, expEnvelope, badError, entropyError,
    ENNReal.toReal_add, Real.exp_nonneg]

def coinWeight (coin : Set.Icc (0 : ℝ) 1) (b : Bool) : ℝ :=
  (bernoulliMeasure true false coin).real {b}

@[simp] theorem coinWeight_true (coin : Set.Icc (0 : ℝ) 1) :
    coinWeight coin true = coin :=
  bernoulliMeasure_real_apply_of_mem_of_notMem coin (MeasurableSet.singleton _)
    (by simp) (by simp)

@[simp] theorem coinWeight_false (coin : Set.Icc (0 : ℝ) 1) :
    coinWeight coin false = 1 - coin :=
  bernoulliMeasure_real_apply_of_notMem_of_mem coin (MeasurableSet.singleton _)
    (by simp) (by simp)

theorem patternWeight_product {N : ℕ} (coin : Set.Icc (0 : ℝ) 1)
    (b : Fin N → Bool) : patternWeight coin b = ∏ i, coinWeight coin (b i) := by
  simp only [patternWeight, patternMeasure, coinWeight, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]

open InterleavedHiding

private theorem push_mixture {X Y Θ : Type} [Fintype X] [Fintype Θ] (out : X → Y)
    (w : Θ → ℝ) (p : Θ → X → ℝ) (y : Y) :
    push out (fun x => ∑ b, w b * p b x) y = ∑ b, w b * push out (p b) y := by
  classical
  simp only [push, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : out x = y <;> simp [h]

private theorem joint_mixture {X Y M I : Type} [Fintype X] [Fintype Y] [Fintype M]
    [DecidableEq I] [Fintype I] {s : I → Protocol X Y M} (run : Run s)
    (w : I → Bool → ℝ) (p : I → Bool → X → ℝ) (t : run.Path) (y : I → Y) :
    run.joint (fun i x => ∑ b, w i b * p i b x) t y =
      ∑ b : I → Bool, (∏ i, w i (b i)) * run.joint (fun i => p i (b i)) t y := by
  classical
  induction run generalizing p with
  | abort => simp [Run.joint]
  | done out =>
    simp only [Run.joint, push_mixture, Fintype.prod_sum, Finset.prod_mul_distrib]
  | choose s q hq next ih =>
    simp only [Run.joint, ih, Finset.mul_sum, mul_left_comm]
  | send s i msg localNext legal next ih =>
    obtain ⟨m, t⟩ := t
    let p' (j : I) (b : Bool) (x : X) : ℝ :=
      if j = i then restrict msg m (p j b) x else p j b x
    have aggregate :
        Function.update (fun j x => ∑ b, w j b * p j b x) i
          (restrict msg m (fun x => ∑ b, w i b * p i b x)) =
        fun j x => ∑ b, w j b * p' j b x := by
      funext j x
      by_cases hj : j = i
      · subst j
        by_cases hx : msg x = m <;> simp [p', restrict, hx]
      · simp [p', hj]
    have single (b : I → Bool) :
        Function.update (fun j => p j (b j)) i (restrict msg m (p i (b i))) =
          fun j => p' j (b j) := by
      funext j x
      by_cases hj : j = i
      · subst j; simp [p']
      · simp [p', hj]
    simp only [Run.joint, aggregate, single]
    exact ih m p' t
  | receive s i localNext legal q hq next ih =>
    simp only [Run.joint, ih, Finset.mul_sum, mul_left_comm]

private theorem label_mixture {X S B Θ : Type} [Fintype X] [Fintype S] [Fintype Θ]
    (hash : S → X → B) (w : Θ → ℝ) (p : Θ → X → ℝ) (z : S × B) :
    label hash (fun x => ∑ b, w b * p b x) z = ∑ b, w b * label hash (p b) z := by
  simp only [label, push_mixture, ← mul_div_assoc, ← Finset.sum_div]

/-- Tape membership comes from a deterministic test on each child’s
complete independent input and tape. Each bit has the stated coin law. -/
structure ChildTapes (N : ℕ) (X : Type) [Fintype X] (coin : Set.Icc (0 : ℝ) 1) where
  law : Fin N → X → ℝ
  membership : Fin N → X → Bool
  nonneg : ∀ i x, 0 ≤ law i x
  coin_law : ∀ i b, (∑ x, if membership i x = b then law i x else 0) = coinWeight coin b

namespace ChildTapes

variable {N : ℕ} {X : Type} [Fintype X] {coin : Set.Icc (0 : ℝ) 1}

private theorem pmf_mass (tapes : PMF X) : (∑ x, (tapes x).toReal) = 1 := by
  have h : (∑ x, tapes x) = 1 := by
    simpa only [tsum_fintype] using tapes.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ => tapes.apply_ne_top x), h, ENNReal.toReal_one]

/-- The membership probability computed directly from one complete tape. -/
def iidCoin (tapes : PMF X) (membership : X → Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨∑ x, if membership x then (tapes x).toReal else 0, by
    constructor
    · exact Finset.sum_nonneg fun x _ => by split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
    · rw [← pmf_mass tapes]
      exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg⟩

/-- Each child draws an independent tape from the given complete tape sampler.
The distribution of its membership bit is derived from this sampler. -/
def iid (N : ℕ) (tapes : PMF X) (membership : X → Bool) :
    ChildTapes N X (iidCoin tapes membership) where
  law := fun _ x => (tapes x).toReal
  membership := fun _ => membership
  nonneg := fun _ _ => ENNReal.toReal_nonneg
  coin_law i b := by
    cases b
    · rw [coinWeight_false]
      change (∑ x, if membership x = false then (tapes x).toReal else 0) =
        1 - ∑ x, if membership x then (tapes x).toReal else 0
      rw [← pmf_mass tapes]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by cases membership x <;> simp
    · rw [coinWeight_true]
      rfl

def conditional (T : ChildTapes N X coin) (i : Fin N) (b : Bool) (x : X) : ℝ :=
  if T.membership i x = b then T.law i x / coinWeight coin b else 0

private theorem coinWeight_nonneg (coin : Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ coinWeight coin b :=
  ENNReal.toReal_nonneg

theorem conditional_nonneg (T : ChildTapes N X coin) (i : Fin N) (b : Bool) (x : X) :
    0 ≤ T.conditional i b x := by
  unfold conditional
  split_ifs
  · exact div_nonneg (T.nonneg i x) (coinWeight_nonneg coin b)
  · exact le_rfl

theorem conditional_mass (T : ChildTapes N X coin) (i : Fin N) (b : Bool) :
    (∑ x, T.conditional i b x) ≤ 1 := by
  calc
    (∑ x, T.conditional i b x) = (∑ x, if T.membership i x = b then T.law i x else 0) /
        coinWeight coin b := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by unfold conditional; split_ifs <;> simp
    _ ≤ 1 := by
      rw [T.coin_law]
      by_cases h : coinWeight coin b = 0 <;> simp [h]

theorem split_law (T : ChildTapes N X coin) (i : Fin N) (x : X) :
    T.law i x = ∑ b, coinWeight coin b * T.conditional i b x := by
  classical
  rw [Finset.sum_eq_single (T.membership i x)]
  · simp only [conditional, ite_true]
    by_cases h : coinWeight coin (T.membership i x) = 0
    · have hx : T.law i x ≤ coinWeight coin (T.membership i x) := by
        rw [← T.coin_law i]
        have hsum := Finset.single_le_sum
          (f := fun y => if T.membership i y = T.membership i x then T.law i y else 0)
          (fun y _ => by split_ifs; exact T.nonneg i y; exact le_rfl) (Finset.mem_univ x)
        simpa only [ite_true] using hsum
      simp [h, le_antisymm (hx.trans_eq h) (T.nonneg i x)]
    · field_simp
  · intro b _ h
    simp [conditional, Ne.symm h]
  · simp

end ChildTapes

/-- The conditioned mixture is the exact real output law, derived by
expanding the original product of complete private child tapes. -/
theorem rootLaw_condition {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype S] {N α m k : ℕ} {s : Fin N → Protocol X Y M}
    (children : Run s) (coin : Set.Icc (0 : ℝ) 1) (T : ChildTapes N X coin)
    (hash : S → (Fin N → Y) → Bits α) (encoding : (S × Bits α) ≃ Bits (k+m))
    (R : children.Path → Root.Receiver m k) :
    rootLaw children T.law hash encoding R =
      fun a => ∑ b, patternWeight coin b *
        rootLaw children (fun i => T.conditional i (b i)) hash encoding R a := by
  funext a
  unfold rootLaw Root.output
  dsimp only
  have hlaw : T.law = fun i x => ∑ b, coinWeight coin b * T.conditional i b x :=
    funext fun i => funext fun x => T.split_law i x
  have hj :
      children.joint T.law a.1.1 =
        fun y => ∑ b : Fin N → Bool, (∏ i, coinWeight coin (b i)) *
          children.joint (fun i => T.conditional i (b i)) a.1.1 y := by
    rw [hlaw]
    exact funext (joint_mixture children (fun _ => coinWeight coin) T.conditional a.1.1)
  rw [hj, label_mixture, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [patternWeight_product, mul_left_comm]

private theorem push_nonneg {X Y : Type} [Fintype X] (out : X → Y)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (y : Y) : 0 ≤ push out p y := by
  unfold push
  exact Finset.sum_nonneg fun x _ => by split_ifs; exact hp x; exact le_rfl

private theorem push_mass {X Y : Type} [Fintype X] [Fintype Y]
    (out : X → Y) (p : X → ℝ) : (∑ y, push out p y) = ∑ x, p x := by
  classical
  unfold push
  rw [Finset.sum_comm]
  simp [eq_comm]

private theorem sum_restrict {X M : Type} [Fintype X] [Fintype M]
    (msg : X → M) (p : X → ℝ) : (∑ m, ∑ x, restrict msg m p x) = ∑ x, p x :=
  push_mass msg p

private theorem restrict_nonneg {X M : Type} (msg : X → M) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (m : M) (x : X) : 0 ≤ restrict msg m p x := by
  unfold restrict
  split_ifs
  · exact hp x
  · exact le_rfl

private theorem updated_nonneg {I A : Type} [DecidableEq I] (p : I → A → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (i : I) (q : A → ℝ) (hq : ∀ x, 0 ≤ q x) :
    ∀ j x, 0 ≤ Function.update p i q j x := by
  intro j x
  by_cases h : j = i
  · subst j; simpa using hq x
  · simpa [Function.update_of_ne h] using hp j x

theorem joint_nonneg {X Y M I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {s : I → Protocol X Y M} (run : Run s) (p : I → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (t : run.Path) (y : I → Y) : 0 ≤ run.joint p t y := by
  induction run generalizing p with
  | abort => exact le_rfl
  | done out => exact Finset.prod_nonneg fun i _ => push_nonneg (out i) (p i) (hp i) (y i)
  | choose s q hq next ih => exact mul_nonneg (hq t.1) (ih t.1 p hp t.2)
  | send s i msg localNext legal next ih =>
    exact ih t.1 _ (updated_nonneg p hp i _ (restrict_nonneg msg (p i) (hp i) t.1)) t.2
  | receive s i localNext legal q hq next ih => exact mul_nonneg (hq t.1) (ih t.1 p hp t.2)

theorem joint_mass {X Y M I : Type} [Fintype X] [Fintype Y] [Fintype M]
    [DecidableEq I] [Fintype I] {s : I → Protocol X Y M} (run : Run s)
    (hr : run.valid) (p : I → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) :
    (∑ t : run.Path, ∑ y, run.joint p t y) ≤ ∏ i, ∑ x, p i x := by
  classical
  induction run generalizing p with
  | abort =>
    simpa [Run.joint] using (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => hp i x)
  | done out =>
    change (∑ _ : Unit, ∑ y : I → Y, ∏ i, push (out i) (p i) (y i)) ≤ _
    simp [← Fintype.prod_sum, push_mass]
  | choose s q hq next ih =>
    change (∑ t : Σ m, (next m).Path, ∑ y, q t.1 * (next t.1).joint p t.2 y) ≤ _
    simp only [Fintype.sum_sigma, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (ih m (hr.2 m) p hp) (hq m)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => hp i x) hr.1
  | send s i msg localNext legal next ih =>
    change (∑ t : Σ m, (next m).Path, ∑ y,
      (next t.1).joint (Function.update p i (restrict msg t.1 (p i))) t.2 y) ≤ _
    simp only [Fintype.sum_sigma]
    refine (Finset.sum_le_sum fun m _ =>
      ih m (hr m) _ (updated_nonneg p hp i _ (restrict_nonneg msg (p i) (hp i) m))).trans_eq ?_
    have sumUpdate (q : X → ℝ) :
        (fun j => ∑ x, Function.update p i q j x) =
          Function.update (fun j => ∑ x, p j x) i (∑ x, q x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    simp_rw [sumUpdate, Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.sum_mul, sum_restrict]
    rw [← Finset.prod_update_of_mem (Finset.mem_univ i), Function.update_eq_self]
  | receive s i localNext legal q hq next ih =>
    change (∑ t : Σ m, (next m).Path, ∑ y, q t.1 * (next t.1).joint p t.2 y) ≤ _
    simp only [Fintype.sum_sigma, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (ih m (hr.2 m) p hp) (hq m)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => hp i x) hr.1

private theorem rootLaw_nonneg {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype S] {N α m k : ℕ} {s : Fin N → Protocol X Y M}
    (children : Run s) (p : Fin N → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hash : S → (Fin N → Y) → Bits α) (encoding : (S × Bits α) ≃ Bits (k+m))
    (R : children.Path → Root.Receiver m k) (hR : ∀ v, Root.valid (R v)) (a : _) :
    0 ≤ rootLaw children p hash encoding R a := by
  unfold rootLaw Root.output
  exact mul_nonneg (Root.weight_nonneg _ (hR a.1.1) _) (div_nonneg
    (push_nonneg _ _ (joint_nonneg children p hp a.1.1) _) (Nat.cast_nonneg _))

private theorem rootLaw_mass {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype S] [Nonempty S] {N α m k : ℕ} {s : Fin N → Protocol X Y M}
    (children : Run s) (hc : children.valid) (p : Fin N → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hm : ∀ i, (∑ x, p i x) ≤ 1)
    (hash : S → (Fin N → Y) → Bits α) (encoding : (S × Bits α) ≃ Bits (k+m))
    (R : children.Path → Root.Receiver m k) (hR : ∀ v, Root.valid (R v)) :
    (∑ a, rootLaw children p hash encoding R a) ≤ 1 := by
  classical
  let input (t : children.Path) (y : Bits (k+m)) :=
    label hash (children.joint p t) (encoding.symm y)
  have pos (t) (y) : 0 ≤ input t y :=
    div_nonneg (push_nonneg _ _ (joint_nonneg children p hp t) _) (Nat.cast_nonneg _)
  have asKernel (t : children.Path) (u : InteractiveHashing.PublicTranscript m k) (d : Bits k) :
      rootLaw children p hash encoding R ((t,u),d) =
        ∑ y, input t y * Root.kernel (R t) y (u,d) := by
    simp only [rootLaw, Root.output, Root.kernel, input]
    rw [Finset.sum_eq_single (InteractiveHashing.lookup u d)]
    · simp [mul_comm]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  simp only [Fintype.sum_prod_type, asKernel]
  have hKernel (t : children.Path) :
      (∑ u, ∑ d, ∑ y, input t y * Root.kernel (R t) y (u,d)) ≤ ∑ y, input t y := by
    have reorder :
        (∑ u, ∑ d, ∑ y, input t y * Root.kernel (R t) y (u,d)) =
        ∑ y, ∑ u, ∑ d, input t y * Root.kernel (R t) y (u,d) := by
      calc
        _ = ∑ u, ∑ y, ∑ d, input t y * Root.kernel (R t) y (u,d) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [reorder]
    apply Finset.sum_le_sum
    intro y _
    simpa only [Fintype.sum_prod_type, Finset.mul_sum, mul_one] using
      (mul_le_mul_of_nonneg_left (Root.kernel_mass (R t) (hR t) y) (pos t y))
  refine (Finset.sum_le_sum fun t _ => hKernel t).trans ?_
  have hLabel (t : children.Path) : (∑ y, input t y) = ∑ z, children.joint p t z :=
    (encoding.symm.sum_comp (label hash (children.joint p t))).trans (sum_label _ _)
  simp_rw [hLabel]
  refine (joint_mass children hc p hp).trans ?_
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun x _ => hp i x) (fun i _ => hm i)

theorem score_le_mass {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    {s : Protocol X Y M} {p : X → ℝ} {g : ℝ} (score : s.Attains p g)
    (hp : ∀ x, 0 ≤ p x) : g ≤ ∑ x, p x := by
  induction score with
  | done out p =>
    rw [← push_mass out p]
    apply Real.sqrt_le_iff.mpr
    have hq (y : Y) := push_nonneg out p hp y
    refine ⟨Finset.sum_nonneg fun y _ => hq y, ?_⟩
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun z _ => hq z) (Finset.mem_univ y)) (hq y)
  | abort => exact Finset.sum_nonneg fun x _ => hp x
  | send msg next p g h ih =>
    exact (Finset.sum_le_sum fun m _ => ih m (restrict_nonneg msg p hp m)).trans_eq
      (sum_restrict msg p)
  | receive next p m g h ih => exact ih hp

/-- Statistical hiding for a real complete-tape interleaved experiment.
The selected-child premise is the standalone conditional collision
estimate, used once per selected child. -/
theorem root_hides {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype S] [Nonempty S] {N α m k childWidth γ : ℕ}
    {s : Fin N → Protocol X Y M} (children : Run s) (hc : children.valid)
    (coin : Set.Icc (0 : ℝ) 1) (T : ChildTapes N X coin)
    (hash : S → (Fin N → Y) → Bits α) (hu : UniformCollisions hash)
    (encoding : (S × Bits α) ≃ Bits (k+m))
    (R : children.Path → Root.Receiver m k) (hR : ∀ v, Root.valid (R v))
    (hslack : α + 3 * N ≤ γ * (childWidth - 1)) {δ : ℝ}
    (hbad : (patternMeasure N coin).real {b | successes b < γ} ≤ badError N δ)
    (selected : ∀ i g, (s i).Attains (T.conditional i true) g →
      g ≤ (Real.sqrt ((2 : ℝ) ^ (childWidth - 1)))⁻¹) :
    MaskHiding.totalVariation (rootLaw children T.law hash encoding R)
      (Root.replace (rootLaw children T.law hash encoding R)) ≤ badError N δ + entropyError N := by
  rw [rootLaw_condition children coin T]
  let p (b : Fin N → Bool) (i : Fin N) := T.conditional i (b i)
  refine mix_hides coin hbad (fun b => rootLaw children (p b) hash encoding R)
    (fun b => rootLaw_nonneg children (p b) (fun i => T.conditional_nonneg i (b i)) hash encoding R hR)
    (fun b => rootLaw_mass children hc (p b) (fun i => T.conditional_nonneg i (b i))
      (fun i => T.conditional_mass i (b i)) hash encoding R hR) ?_
  intro b hgood
  refine good_rootLaw children hc (p b) hash hu encoding R hR b hgood hslack ?_
  intro i g attained
  cases hb : b i with
  | false =>
    simpa [childBudget, hb] using (score_le_mass attained (T.conditional_nonneg i (b i))).trans
      (T.conditional_mass i (b i))
  | true =>
    simp only [childBudget, hb, ite_true]
    apply selected i g
    simpa [p, hb] using attained

theorem phase_one {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype S] [Nonempty S] {N m childWidth : ℕ}
    {s : Fin N → Protocol X Y M} (children : Run s) (hc : children.valid)
    (p : Set.Icc (0 : ℝ) 1) (T : ChildTapes N X p) {δ : ℝ}
    (hδp : δ ≤ p) (hkN : childWidth ≤ N) (hδk : (120 : ℝ) ≤ δ * childWidth)
    (hash : S → (Fin N → Y) → Bits (firstWidth N childWidth p δ)) (hu : UniformCollisions hash)
    (encoding : (S × Bits (firstWidth N childWidth p δ)) ≃ Bits (N+m))
    (R : children.Path → Root.Receiver m N) (hR : ∀ v, Root.valid (R v))
    (selected : ∀ i g, (s i).Attains (T.conditional i true) g →
      g ≤ (Real.sqrt ((2 : ℝ) ^ (childWidth - 1)))⁻¹) :
    MaskHiding.totalVariation (rootLaw children T.law hash encoding R)
      (Root.replace (rootLaw children T.law hash encoding R)) ≤ badError N δ + entropyError N :=
  root_hides children hc p T hash hu encoding R hR (first_slack hkN hδp p.2.2 hδk)
    (first_bad ((k_pos hδk).trans_le hkN) p (delta_pos hδk).le) selected

/-- The second-phase experiment can keep the complete first-opening
histories in each child's public path, with their original probabilities. -/
theorem phase_two {X Y M S : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype S] [Nonempty S] {N m childWidth : ℕ}
    {s : Fin N → Protocol X Y M} (children : Run s) (hc : children.valid)
    (p r : Set.Icc (0 : ℝ) 1) (T : ChildTapes N X r) {δ : ℝ}
    (hδp : δ ≤ p) (hr : 1 - p + δ ≤ (r : ℝ)) (hkN : childWidth ≤ N)
    (hδk : (120 : ℝ) ≤ δ * childWidth)
    (hash : S → (Fin N → Y) → Bits (secondWidth N childWidth p δ)) (hu : UniformCollisions hash)
    (encoding : (S × Bits (secondWidth N childWidth p δ)) ≃ Bits (N+m))
    (R : children.Path → Root.Receiver m N) (hR : ∀ v, Root.valid (R v))
    (selected : ∀ i g, (s i).Attains (T.conditional i true) g →
      g ≤ (Real.sqrt ((2 : ℝ) ^ (childWidth - 1)))⁻¹) :
    MaskHiding.totalVariation (rootLaw children T.law hash encoding R)
      (Root.replace (rootLaw children T.law hash encoding R)) ≤ badError N δ + entropyError N :=
  root_hides children hc r T hash hu encoding R hR (second_slack hkN hδp p.2.2 hδk)
    (second_bad ((k_pos hδk).trans_le hkN) p r (delta_pos hδk).le hr) selected

/-- Adjoining a common abort law changes neither distance nor its original
weights. The completed and abort alphabets can retain distinct public views. -/
theorem commonAbort {A C : Type} [Fintype A] [Fintype C] {k : ℕ}
    (abort : A → ℝ) (completed : C × Bits k → ℝ) :
    MaskHiding.totalVariation (Sum.elim abort completed)
      (Sum.elim abort (Root.replace completed)) =
        MaskHiding.totalVariation completed (Root.replace completed) := by
  simp [MaskHiding.totalVariation, Fintype.sum_sum_type]

/-- Average over the original complete first-opening probabilities.
Each first opening remains in the receiver's public view. -/
theorem publicPrefix_hides {Θ C : Type} [Fintype Θ] [Fintype C] {k : ℕ}
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (hm : (∑ θ, w θ) ≤ 1)
    (law : Θ → C × Bits k → ℝ) {error : ℝ} (hError : 0 ≤ error)
    (localHiding : ∀ θ, w θ ≠ 0 →
      MaskHiding.totalVariation (law θ) (Root.replace (law θ)) ≤ error) :
    let real := fun a : (Θ × C) × Bits k => w a.1.1 * law a.1.1 (a.1.2, a.2)
    MaskHiding.totalVariation real (Root.replace real) ≤ error := by
  dsimp only
  have replaceTag (a : (Θ × C) × Bits k) :
      Root.replace (fun a : (Θ × C) × Bits k => w a.1.1 * law a.1.1 (a.1.2, a.2)) a =
      w a.1.1 * Root.replace (law a.1.1) (a.1.2, a.2) := by
    simp only [Root.replace, ← Finset.mul_sum, mul_div_assoc]
  have tagged :
      MaskHiding.totalVariation (fun a : (Θ × C) × Bits k => w a.1.1 * law a.1.1 (a.1.2, a.2))
        (Root.replace (fun a : (Θ × C) × Bits k => w a.1.1 * law a.1.1 (a.1.2, a.2))) =
        ∑ θ, w θ * MaskHiding.totalVariation (law θ) (Root.replace (law θ)) := by
    simp only [MaskHiding.totalVariation, replaceTag, ← mul_sub, abs_mul, Fintype.sum_prod_type,
      abs_of_nonneg (hw _), ← Finset.mul_sum]
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc]
  rw [tagged]
  refine (Finset.sum_le_sum fun θ _ => show w θ * _ ≤ w θ * error from ?_).trans ?_
  · by_cases h : w θ = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (localHiding θ h) (hw θ)
  · rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hError hm

/-- Lift hiding to the receiver and reference when their common conditional
state depends on the full public view. Abort probabilities and abort blocks
are the same in both experiments. -/
theorem quantumView_hides {A C : Type} [Fintype A] [Fintype C] [DecidableEq A]
    [DecidableEq C] {k dim : ℕ}
    (abort : A → ℝ) (completed : C × Bits k → ℝ)
    (ρ : Sum A C → Operator dim)
    (hpos : ∀ t, (ρ t).PosSemidef) (htrace : ∀ t, (ρ t).trace = 1)
    (hnAbort : ∀ a, 0 ≤ abort a) (hnCompleted : ∀ a, 0 ≤ completed a)
    (hmass : (∑ a, abort a) + (∑ a, completed a) = 1)
    {ε : ℝ} (hh : MaskHiding.totalVariation completed (Root.replace completed) ≤ ε) :
    let p := fun b => Sum.elim abort (if b then Root.replace completed else completed)
    let hn : ∀ b a, 0 ≤ p b a := by
      intro b a
      cases a with
      | inl c => exact hnAbort c
      | inr c =>
        cases b
        · exact hnCompleted c
        · exact div_nonneg (Finset.sum_nonneg fun d _ => hnCompleted (c.1,d)) (Nat.cast_nonneg _)
    let hm : ∀ b, (∑ a, p b a) = 1 := by
      have hReplace : (∑ a, Root.replace completed a) = ∑ a, completed a := by
        simp only [Fintype.sum_prod_type, Root.replace, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun c _ => mul_div_cancel₀ _ (by positivity)
      intro b
      cases b <;> simpa [p, Fintype.sum_sum_type, hReplace] using hmass
    (TranscriptDistance.views p (fun t => ρ (t.map id Prod.fst)) hn hm
      (fun t => hpos (t.map id Prod.fst)) (fun t => htrace (t.map id Prod.fst))).traceDistance ≤
        ENNReal.ofReal ε := by
  dsimp only
  rw [TranscriptDistance.traceDistance_views]
  apply ENNReal.ofReal_le_ofReal
  exact (commonAbort abort completed).trans_le hh

end

end OwfCommit.NativeRootHiding
