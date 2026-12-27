import OwfCommit.Hashing.NativeToeplitz
import OwfCommit.Extraction.SourceBucket

/-! The collision bound at the actual native source and parent IH nodes. -/
namespace OwfCommit.NativeNodeHiding

open NativeHonestTree InteractiveHashing SeededTreeHiding ClassicalInteraction
open scoped Classical
noncomputable section

abbrev Hash (N : NodeSpec) := NativeIHSource.matrixHash (u := N.inputWidth)
  (a := N.hashWidth) (s := N.seedWidth)

private theorem encoding_width (N : NodeSpec) : N.seedWidth + N.hashWidth = N.outputWidth + N.challenges := by
  have ho := N.outputFit
  have hh := N.hashFit
  unfold NodeSpec.seedWidth NodeSpec.challenges
  omega

def encoding (N : NodeSpec) : Bits N.seedWidth × Bits N.hashWidth ≃ Bits (N.outputWidth + N.challenges) :=
  (Fin.appendEquiv N.seedWidth N.hashWidth).trans
    ((finCongr (encoding_width N)).arrowCongr (Equiv.refl Bool))

@[simp] theorem encoding_label (N : NodeSpec) (x : Bits N.inputWidth) (g : Bits N.seedWidth) :
    encoding N (g, Hash N g x) = N.label x g := rfl

def labelPrior (N : NodeSpec) (p : Bits N.inputWidth → ℝ) : Bits (N.outputWidth + N.challenges) → ℝ :=
  fun z => SeededTreeHiding.label (Hash N) p ((encoding N).symm z)

theorem labelPrior_actual (N : NodeSpec) (p : Bits N.inputWidth → ℝ) (z : Bits (N.outputWidth + N.challenges)) :
    labelPrior N p z = InterleavedHiding.push (fun a : Bits N.inputWidth × Bits N.seedWidth => N.label a.1 a.2)
      (fun a => p a.1 / Fintype.card (Bits N.seedWidth)) z := by
  obtain ⟨⟨g,h⟩,rfl⟩ := (encoding N).surjective z
  simp only [labelPrior, Equiv.symm_apply_apply, SeededTreeHiding.label, InterleavedHiding.push,
    Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single g]
  · by_cases eq : Hash N g x = h
    · simp [← encoding_label, eq]
    · simp [← encoding_label, eq]
  · intro g' _ ne
    simp [← encoding_label, ne]
  · simp

theorem completed_iff (N : NodeSpec) (x : Bits N.inputWidth) (g : Bits N.seedWidth)
    (t : PublicTranscript N.challenges N.outputWidth) (d : Bits N.outputWidth) :
    (N.localRun x g (exchanges 0 t) = .complete t ∧
      privateIndex (m := N.challenges) (N.label x g) = d) ↔ N.label x g = lookup t d := by
  constructor
  · rintro ⟨run,index⟩
    have hn := (complete_exchange 0 (N.label x g) (exchanges 0 t) t run).2
    rw [← index, ← hn, lookup_honest]
  · intro eq
    refine ⟨?_,by rw [eq, privateIndex_lookup]⟩
    have h := process_honest 0 (challenges t) (N.label x g)
    have good : honestTranscript (challenges t) (N.label x g) = t := eq ▸ honest_lookup t d
    rw [good] at h
    exact h

theorem nativeFiber (N : NodeSpec) (p : Bits N.inputWidth → ℝ) {messages : Finset Message}
    (Q : ReplyPolicy messages) (pre : Transcript) (t : PublicTranscript N.challenges N.outputWidth)
    (d : Bits N.outputWidth) :
    Root.weight (policyReceiver Q N.challenges N.outputWidth 0 pre 1) t * labelPrior N p (lookup t d) =
      wireMass Q pre (exchanges 0 t) * ∑ x : Bits N.inputWidth, ∑ g : Bits N.seedWidth,
        if N.localRun x g (exchanges 0 t) = .complete t ∧ privateIndex (m := N.challenges) (N.label x g) = d
        then p x / Fintype.card (Bits N.seedWidth) else 0 := by
  simp only [policyReceiver_weight, one_mul, completed_iff, labelPrior_actual, InterleavedHiding.push,
    Fintype.sum_prod_type]

/-- The actual padded node sends the appropriate seed/hash label into IH. -/
theorem nodeBound {V : Type} [Fintype V] (N : NodeSpec) (p : V → Bits N.inputWidth → ℝ)
    (hp : ∀ v x, 0 ≤ p v x) (mass : ∑ v, ∑ x, p v x ≤ 1)
    (slack : (∑ v, sqrtCollision (p v)) ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹)
    (R : V → Root.Receiver N.challenges N.outputWidth) (valid : ∀ v, Root.valid (R v)) :
    (∑ v, Root.collision (R v) (labelPrior N (p v))) ≤ Real.sqrt 2 / Real.sqrt ((2 : ℝ)^N.outputWidth) := by
  refine Root.node_collision_le (Hash N) (NativeToeplitz.node N) (encoding N) p hp mass ?_ R valid
  simpa using slack

theorem zeroLabel (N : NodeSpec) (zero : N.hashWidth = 0) (p : Bits N.inputWidth → ℝ)
    (z : Bits (N.outputWidth + N.challenges)) :
    labelPrior N p z = (∑ x, p x) / Fintype.card (Bits N.seedWidth) := by
  have unique : Subsingleton (Bits N.hashWidth) := by rw [zero]; infer_instance
  have eq (x : Bits N.inputWidth) : Hash N ((encoding N).symm z).1 x = ((encoding N).symm z).2 :=
    Subsingleton.elim _ _
  simp only [labelPrior, SeededTreeHiding.label, InterleavedHiding.push, eq, ite_true]

theorem nodeZero {V : Type} [Fintype V] (N : NodeSpec) (zero : N.hashWidth = 0)
    (p : V → Bits N.inputWidth → ℝ) (hp : ∀ v x, 0 ≤ p v x) (mass : ∑ v, ∑ x, p v x ≤ 1)
    (R : V → Root.Receiver N.challenges N.outputWidth) (valid : ∀ v, Root.valid (R v)) :
    (∑ v, Root.collision (R v) (labelPrior N (p v))) ≤ (Real.sqrt ((2 : ℝ)^N.outputWidth))⁻¹ := by
  have normEncoding (v : V) : sqrtCollision (labelPrior N (p v)) =
      sqrtCollision (SeededTreeHiding.label (Hash N) (p v)) := by
    unfold sqrtCollision labelPrior
    exact congrArg Real.sqrt ((encoding N).symm.sum_comp (fun z => SeededTreeHiding.label (Hash N) (p v) z ^ 2))
  have label := label_collision_le (Hash N) (NativeToeplitz.node N) p hp mass
  have card : (Fintype.card (Bits N.seedWidth × Bits N.hashWidth) : ℝ) =
      (2 : ℝ)^(N.outputWidth + N.challenges) := by
    rw [Fintype.card_congr (encoding N)]
    simp
  have bcard : (Fintype.card (Bits N.hashWidth) : ℝ) = 1 := by simp [zero]
  rw [card, bcard, sub_self, Real.sqrt_zero, zero_mul, add_zero] at label
  calc
    _ ≤ ∑ v, Real.sqrt ((2 : ℝ)^N.challenges) * sqrtCollision (labelPrior N (p v)) :=
      Finset.sum_le_sum fun v _ => Root.collision_le _ (valid v) _
    _ ≤ Real.sqrt ((2 : ℝ)^N.challenges) * (1 / Real.sqrt ((2 : ℝ)^(N.outputWidth + N.challenges))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [normEncoding] using label) (Real.sqrt_nonneg _)
    _ = _ := by rw [pow_add, Real.sqrt_mul (by positivity)]; field_simp

def uniformOn {X : Type} (s : Finset X) (x : X) : ℝ := if x ∈ s then (s.card : ℝ)⁻¹ else 0

private theorem uniformOn_nonneg {X : Type} (s : Finset X) (x : X) : 0 ≤ uniformOn s x := by
  unfold uniformOn
  split <;> positivity

private theorem sum_uniformOn {X : Type} [Fintype X] (s : Finset X) : ∑ x, uniformOn s x ≤ 1 := by
  unfold uniformOn
  have hf : (Finset.univ.filter (fun x => x ∈ s)) = s := by ext x; simp
  rw [← Finset.sum_filter, hf]
  by_cases empty : s.card = 0 <;> simp [Finset.sum_const, nsmul_eq_mul, empty]

private theorem sqrtCollision_le_atom {X : Type} [Fintype X] (p : X → ℝ) {b : ℝ}
    (hp : ∀ x, 0 ≤ p x) (mass : ∑ x, p x ≤ 1) (hb : 0 ≤ b) (atom : ∀ x, p x ≤ b) :
    sqrtCollision p ≤ Real.sqrt b := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ x, b * p x := Finset.sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (atom x) (hp x)
    _ ≤ b := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hb mass

def coverSet {n : ℕ} (E : Bits n → Prop) : Finset (Bits n) := Finset.univ.filter E

@[simp] theorem mem_coverSet {n : ℕ} {E : Bits n → Prop} (x : Bits n) : x ∈ coverSet E ↔ E x := by
  simp [coverSet]

def sourceFirstPrior {n u : ℕ} (f : Bits n → Bits u) (t : ℕ) : Bits u → ℝ :=
  InterleavedHiding.push f (uniformOn (coverSet (SourceBucket.first f t)))

def sourceFiber {n u : ℕ} (f : Bits n → Bits u) (y : Bits u) : Finset (Bits n) := coverSet (fun x => f x = y)

private def imageFiber {X Y : Type} (f : X → Y) (s : Finset X) (y : Y) : Finset X := s.filter (fun x => f x = y)

private theorem mem_imageFiber {X Y : Type} {f : X → Y} {s : Finset X} {x : X} {y : Y} :
    x ∈ imageFiber f s y ↔ x ∈ s ∧ f x = y := Finset.mem_filter

private theorem image_uniformOn {X Y : Type} [Fintype X] (f : X → Y) (s : Finset X) (y : Y) :
    InterleavedHiding.push f (uniformOn s) y = ((imageFiber f s y).card : ℝ) / s.card := by
  unfold InterleavedHiding.push uniformOn
  have hf : (Finset.univ.filter (fun x => x ∈ s)) = s := by ext x; simp
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_comm, hf]
  simp [div_eq_mul_inv, nsmul_eq_mul, imageFiber]

private theorem sum_push {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (p : X → ℝ) :
    ∑ y, InterleavedHiding.push f p y = ∑ x, p x := by
  unfold InterleavedHiding.push
  rw [Finset.sum_comm]
  simp [eq_comm]

private theorem push_nonneg {X Y : Type} [Fintype X] (f : X → Y) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (y : Y) : 0 ≤ InterleavedHiding.push f p y := by
  unfold InterleavedHiding.push
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hp]

private theorem firstAtom {n u t : ℕ} (f : Bits n → Bits u) (hn : 0 < n) (ht : 1 < t)
    (overlap : 1 / (n : ℝ) ≤ SourceBucket.uniformMass (fun x => SourceBucket.first f t x ∧ SourceBucket.second f t x))
    (y : Bits u) : sourceFirstPrior f t y ≤ (n : ℝ) * (1 / (2 : ℝ)^(t-1)) := by
  let good := coverSet (SourceBucket.first f t)
  have hg : 1 / (n : ℝ) ≤ (good.card : ℝ) / (2 : ℝ)^n := by
    change 1 / (n : ℝ) ≤ ((coverSet (fun x => SourceBucket.first f t x ∧ SourceBucket.second f t x)).card : ℝ) /
      (2 : ℝ)^n at overlap
    refine overlap.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Nat.cast_le.mpr (Finset.card_le_card fun x hx => (mem_coverSet x).2 ((mem_coverSet x).1 hx).1)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgPos : 0 < (good.card : ℝ) := by
    have h := (div_pos one_pos hnR).trans_le hg
    exact (div_pos_iff.mp h).resolve_right (by simp) |>.1
  have hden : (2 : ℝ)^n ≤ (n : ℝ) * good.card := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^n)).mp hg
    rw [one_div, inv_mul_eq_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hnR).mp h
  rw [sourceFirstPrior, image_uniformOn]
  change ((imageFiber f good y).card : ℝ) / good.card ≤ _
  by_cases nonempty : (imageFiber f good y).Nonempty
  · obtain ⟨x,hx⟩ := nonempty
    obtain ⟨member, same⟩ := mem_imageFiber.mp hx
    subst y
    have heavy := (mem_coverSet x).mp member
    have upper := heavy.resolve_left (by omega : t ≠ 1)
    have subset : imageFiber f good (f x) ⊆ sourceFiber f (f x) := by
      intro z hz
      exact (mem_coverSet z).mpr (mem_imageFiber.mp hz).2
    have cardB : ((imageFiber f good (f x)).card : ℝ) ≤
        (1 / (2 : ℝ)^(t-1)) * (2 : ℝ)^n := by
      have upper' : (sourceFiber f (f x)).card / (2 : ℝ)^n < 1 / (2 : ℝ)^(t-1) := upper
      calc
        _ ≤ ((sourceFiber f (f x)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card subset)
        _ ≤ _ := ((div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^n)).mp upper').le
    apply (div_le_iff₀ hgPos).mpr
    exact cardB.trans ((mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 1 / 2^(t-1))).trans_eq (by ring))
  · have empty : imageFiber f good y = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp only [empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

def weakRate (k : ℕ) : ℝ := (Real.sqrt ((2 : ℝ)^(k-1)))⁻¹

theorem rate_eq {k : ℕ} (positive : 0 < k) :
    Real.sqrt 2 / Real.sqrt ((2 : ℝ)^k) = weakRate k := by
  have power : (2 : ℝ)^k = (2 : ℝ)^(k-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel positive]
  rw [weakRate, power, Real.sqrt_mul (by positivity)]
  field_simp

private theorem sqrt_inverse_pow_antitone {a b : ℕ} (le : a ≤ b) :
    (Real.sqrt ((2 : ℝ)^b))⁻¹ ≤ (Real.sqrt ((2 : ℝ)^a))⁻¹ := by
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) le))

theorem weakWire (N : NodeSpec) (positive : 0 < N.outputWidth) (p : Bits N.inputWidth → ℝ)
    (nonneg : ∀ x, 0 ≤ p x) (mass : ∑ x, p x ≤ 1)
    (slack : 0 < N.hashWidth → sqrtCollision p ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) :
    Root.collision (policyReceiver Q N.challenges N.outputWidth 0 pre 1) (labelPrior N p) ≤ weakRate N.outputWidth := by
  let R := policyReceiver Q N.challenges N.outputWidth 0 pre 1
  have valid : Root.valid R := policyReceiver_valid Q _ _ _ _ 1 (by norm_num)
  by_cases zero : N.hashWidth = 0
  · have stronger := nodeZero N zero (fun _ : Unit => p) (fun _ => nonneg)
      (by simpa only [Fintype.sum_unique] using mass) (fun _ => R) (fun _ => valid)
    simp only [Fintype.sum_unique] at stronger
    exact stronger.trans (sqrt_inverse_pow_antitone (Nat.sub_le _ _))
  · have nonzero := slack (Nat.pos_of_ne_zero zero)
    have bound := nodeBound N (fun _ : Unit => p) (fun _ => nonneg)
      (by simpa only [Fintype.sum_unique] using mass) (by simpa only [Fintype.sum_unique] using nonzero)
      (fun _ => R) (fun _ => valid)
    simpa only [Fintype.sum_unique, rate_eq positive] using bound

private theorem firstSlack {n u t L a : ℕ} (f : Bits n → Bits u) (positive : 0 < n)
    (log : n ≤ 2^L) (width : a = t - (2*L+4)) (active : 0 < a)
    (overlap : 1/(n : ℝ) ≤ SourceBucket.uniformMass (fun x => SourceBucket.first f t x ∧ SourceBucket.second f t x)) :
    sqrtCollision (sourceFirstPrior f t) ≤ (Real.sqrt (8 * (2 : ℝ)^a))⁻¹ := by
  have exponent : t-1 = a + 2*L + 3 := by omega
  have denominator : (2 : ℝ)^(t-1) = (8 * (2 : ℝ)^a) * (2 : ℝ)^(2*L) := by
    rw [exponent, pow_add, pow_add]
    norm_num
    ring
  have grows : (n : ℝ) ≤ (2 : ℝ)^(2*L) :=
    (show (n : ℝ) ≤ (2 : ℝ)^L by exact_mod_cast log).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have numeric : (n : ℝ) * (1 / (2 : ℝ)^(t-1)) ≤ (8 * (2 : ℝ)^a)⁻¹ := by
    calc
      _ = (n : ℝ) / (2 : ℝ)^(t-1) := by ring
      _ ≤ (2 : ℝ)^(2*L) / (2 : ℝ)^(t-1) := div_le_div_of_nonneg_right grows (by positivity)
      _ = _ := by rw [denominator]; field_simp
  rw [← Real.sqrt_inv]
  refine sqrtCollision_le_atom _ (push_nonneg f _ (uniformOn_nonneg _)) ?_ (by positivity)
    (fun y => (firstAtom f positive (by omega : 1 < t) overlap y).trans numeric)
  rw [sourceFirstPrior, sum_push]
  exact sum_uniformOn _

theorem sourceFirstPrior_admissible (N : NodeSpec) {n t L : ℕ} (f : Bits n → Bits N.inputWidth)
    (positive : 0 < n) (log : n ≤ 2^L)
    (width : N.hashWidth = t - (2*L+4))
    (overlap : 1/(n : ℝ) ≤ SourceBucket.uniformMass (fun x => SourceBucket.first f t x ∧ SourceBucket.second f t x)) :
    (∀ y, 0 ≤ sourceFirstPrior f t y) ∧ (∑ y, sourceFirstPrior f t y) ≤ 1 ∧
      (0 < N.hashWidth → sqrtCollision (sourceFirstPrior f t) ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · exact push_nonneg f _ (uniformOn_nonneg _)
  · rw [sourceFirstPrior, sum_push]
    exact sum_uniformOn _
  · exact fun h => firstSlack f positive log width h overlap

theorem sourceFirst (N : NodeSpec) {n t L : ℕ} (f : Bits n → Bits N.inputWidth)
    (positive : 0 < n) (log : n ≤ 2^L) (outPos : 0 < N.outputWidth)
    (width : N.hashWidth = t - (2*L+4))
    (overlap : 1/(n : ℝ) ≤ SourceBucket.uniformMass (fun x => SourceBucket.first f t x ∧ SourceBucket.second f t x))
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) :
    Root.collision (policyReceiver Q N.challenges N.outputWidth 0 pre 1)
      (labelPrior N (sourceFirstPrior f t)) ≤ weakRate N.outputWidth := by
  obtain ⟨nonneg, mass, slack⟩ := sourceFirstPrior_admissible N f positive log width overlap
  exact weakWire N outPos _ nonneg mass slack Q pre

/-- The fixed first opening reads the source image, recorded seed, valid
wire, and the private index. Its unnormalized mass still carries the
original source and seed weights. -/
private def readImage {X Y : Type} (f : X → Y) (p : X → ℝ) (likelihood : Y → ℝ) (y : Y) (x : X) : ℝ :=
  if f x = y then likelihood (f x) * p x else 0

def firstOpenWeight (N : NodeSpec) {n cut : ℕ} (f : Bits n → Bits N.inputWidth)
    (y : Bits N.inputWidth) (g : Bits N.seedWidth) (t : PublicTranscript N.challenges N.outputWidth)
    (d : Bits N.outputWidth) {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (x : Bits n) : ℝ :=
  readImage f (uniformOn (coverSet (SourceBucket.second f cut)))
    (fun image => if N.label image g = lookup t d then
      wireMass Q pre (exchanges 0 t) / Fintype.card (Bits N.seedWidth) else 0) y x

theorem firstOpenWeight_actual (N : NodeSpec) {n cut : ℕ} (f : Bits n → Bits N.inputWidth)
    (y : Bits N.inputWidth) (g : Bits N.seedWidth) (t : PublicTranscript N.challenges N.outputWidth)
    (d : Bits N.outputWidth) {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (x : Bits n) :
    firstOpenWeight N (cut := cut) f y g t d Q pre x =
    if f x = y ∧ N.localRun (f x) g (exchanges 0 t) = .complete t ∧
        privateIndex (m := N.challenges) (N.label (f x) g) = d then
      (wireMass Q pre (exchanges 0 t) / Fintype.card (Bits N.seedWidth)) *
        uniformOn (coverSet (SourceBucket.second f cut)) x else 0 := by
  simp only [firstOpenWeight, readImage, completed_iff]
  by_cases image : f x = y <;> by_cases completed : N.label (f x) g = lookup t d <;> simp [image, completed]

theorem firstOpenWeight_heavy (N : NodeSpec) {n cut : ℕ} (f : Bits n → Bits N.inputWidth)
    (y : Bits N.inputWidth) (g : Bits N.seedWidth) (t : PublicTranscript N.challenges N.outputWidth)
    (d : Bits N.outputWidth) {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (positive : 0 < ∑ x, firstOpenWeight N (cut := cut) f y g t d Q pre x) :
    1 / (2 : ℝ)^cut ≤ SourceBucket.imageMass f y := by
  by_contra absent
  have none (x : Bits n) : firstOpenWeight N (cut := cut) f y g t d Q pre x = 0 := by
    by_cases same : f x = y
    · have off : x ∉ coverSet (SourceBucket.second f cut) := by
        rw [mem_coverSet, SourceBucket.second, same]
        exact absent
      simp [firstOpenWeight, readImage, same, uniformOn, off]
    · simp [firstOpenWeight, readImage, same]
  simp only [none, Finset.sum_const_zero, lt_self_iff_false] at positive

def normalize {X : Type} [Fintype X] (p : X → ℝ) : X → ℝ := fun x => p x / ∑ z, p z

private theorem normalize_const_fiber {X : Type} [Fintype X] (s : Finset X) (a : ℝ)
    (positive : 0 < ∑ x : X, (if x ∈ s then a else 0)) :
    normalize (fun x => if x ∈ s then a else 0) = uniformOn s := by
  have eq : (∑ x : X, if x ∈ s then a else 0) = s.card * a := by
    have hf : (Finset.univ.filter (fun x => x ∈ s)) = s := by ext x; simp
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
  rw [eq] at positive
  funext x
  unfold normalize uniformOn
  rw [eq]
  by_cases mem : x ∈ s
  · have nz : a ≠ 0 := by intro h; simp [h] at positive
    simp only [mem, ite_true]
    field_simp
  · simp [mem]

private theorem imagePosterior {X Y : Type} [Fintype X] (f : X → Y) (y : Y)
    (good fiber : Finset X) (members : ∀ x, x ∈ fiber ↔ f x = y) (allGood : fiber ⊆ good)
    (likelihood : Y → ℝ) (positive : 0 < ∑ x, readImage f (uniformOn good) likelihood y x) :
    normalize (readImage f (uniformOn good) likelihood y) = uniformOn fiber := by
  have law : readImage f (uniformOn good) likelihood y =
      fun x => if x ∈ fiber then likelihood y * (good.card : ℝ)⁻¹ else 0 := by
    funext x
    by_cases hx : f x = y
    · simp [readImage, uniformOn, hx, members x, allGood ((members x).2 hx)]
    · simp [readImage, hx, members x]
  rw [law] at positive ⊢
  exact normalize_const_fiber _ _ positive

theorem firstPosterior (N : NodeSpec) {n cut : ℕ} (f : Bits n → Bits N.inputWidth)
    (y : Bits N.inputWidth) (heavy : 1 / (2 : ℝ)^cut ≤ SourceBucket.imageMass f y)
    (g : Bits N.seedWidth) (t : PublicTranscript N.challenges N.outputWidth) (d : Bits N.outputWidth)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (positive : 0 < ∑ x, firstOpenWeight N (cut := cut) f y g t d Q pre x) :
    normalize (firstOpenWeight N (cut := cut) f y g t d Q pre) = uniformOn (sourceFiber f y) := by
  have subset : sourceFiber f y ⊆ coverSet (SourceBucket.second f cut) := by
    intro x member
    have hx : f x = y := (mem_coverSet x).mp member
    exact (mem_coverSet x).2 (by simpa only [SourceBucket.second, hx] using heavy)
  exact imagePosterior f y _ _ (fun x => mem_coverSet x) subset _ positive

private theorem image_uniform_embedding {X Y : Type} [Fintype X] (s : Finset X) (e : X ↪ Y) :
    InterleavedHiding.push e (uniformOn s) = uniformOn (s.map e) := by
  funext y
  rw [image_uniformOn]
  by_cases h : y ∈ s.map e
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
    have singleton : imageFiber e s (e x) = {x} := by
      ext z
      rw [mem_imageFiber, Finset.mem_singleton, e.injective.eq_iff]
      exact ⟨And.right, fun eq => ⟨eq.symm ▸ hx,eq⟩⟩
    simp [uniformOn, hx, singleton, one_div]
  · have empty : imageFiber e s y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have ⟨mem,eq⟩ := mem_imageFiber.mp hx
      exact h (Finset.mem_map.mpr ⟨x,mem,eq⟩)
    simp [uniformOn, h, empty]

theorem fiberCard {n u cut : ℕ} (f : Bits n → Bits u) (y : Bits u) (range : cut ≤ n)
    (heavy : 1 / (2 : ℝ)^cut ≤ SourceBucket.imageMass f y) :
    (2 : ℝ)^(n-cut) ≤ (sourceFiber f y).card := by
  have he : (2 : ℝ)^n = (2 : ℝ)^(n-cut) * (2 : ℝ)^cut := by
    rw [← pow_add, Nat.sub_add_cancel range]
  have raw : 1 / (2 : ℝ)^cut ≤ (sourceFiber f y).card / (2 : ℝ)^n := heavy
  have mul := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^n)).mp raw
  calc
    _ = 1 / (2 : ℝ)^cut * (2 : ℝ)^n := by rw [he]; field_simp
    _ ≤ _ := mul

theorem sourceSecondFiberPrior_admissible (N : NodeSpec) {n u cut L : ℕ} (f : Bits n → Bits u) (y : Bits u)
    (e : Bits n ↪ Bits N.inputWidth) (range : cut ≤ n)
    (heavy : 1 / (2 : ℝ)^cut ≤ SourceBucket.imageMass f y)
    (width : N.hashWidth = n - cut - (2*L+4)) :
    let p := InterleavedHiding.push e (uniformOn (sourceFiber f y))
    (∀ z, 0 ≤ p z) ∧ (∑ z, p z) ≤ 1 ∧
      (0 < N.hashWidth → sqrtCollision p ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹) := by
  dsimp only
  rw [image_uniform_embedding]
  refine ⟨uniformOn_nonneg _, sum_uniformOn _, fun active => ?_⟩
  have exponent : N.hashWidth+3 ≤ n-cut := by omega
  have cap : 8 * (2 : ℝ)^N.hashWidth ≤ ((sourceFiber f y).map e).card := by
    rw [Finset.card_map]
    calc
      _ = (2 : ℝ)^(N.hashWidth+3) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ)^(n-cut) := pow_le_pow_right₀ (by norm_num) exponent
      _ ≤ _ := fiberCard f y range heavy
  rw [← Real.sqrt_inv]
  apply sqrtCollision_le_atom _ (uniformOn_nonneg _) (sum_uniformOn _) (by positivity)
  intro z
  unfold uniformOn
  split
  · rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) cap
  · positivity

theorem sourceSecondFiber (N : NodeSpec) {n u cut L : ℕ} (f : Bits n → Bits u) (y : Bits u)
    (e : Bits n ↪ Bits N.inputWidth) (range : cut ≤ n)
    (heavy : 1 / (2 : ℝ)^cut ≤ SourceBucket.imageMass f y) (outPos : 0 < N.outputWidth)
    (width : N.hashWidth = n - cut - (2*L+4)) {messages : Finset Message}
    (Q : ReplyPolicy messages) (pre : Transcript) :
    Root.collision (policyReceiver Q N.challenges N.outputWidth 0 pre 1)
      (labelPrior N (InterleavedHiding.push e (uniformOn (sourceFiber f y)))) ≤ weakRate N.outputWidth := by
  obtain ⟨nonneg, mass, slack⟩ := sourceSecondFiberPrior_admissible N f y e range heavy width
  exact weakWire N outPos _ nonneg mass slack Q pre

/-- After any positive complete first opening of a heavy image, the
second sender uses the same hidden source input with a fresh seed. -/
theorem sourceSecond (N₁ N₂ : NodeSpec) {n cut L : ℕ} (f : Bits n → Bits N₁.inputWidth)
    (e : Bits n ↪ Bits N₂.inputWidth) (y : Bits N₁.inputWidth) (range : cut ≤ n)
    (outPos : 0 < N₂.outputWidth)
    (width : N₂.hashWidth = n - cut - (2*L+4)) (g : Bits N₁.seedWidth)
    (t : PublicTranscript N₁.challenges N₁.outputWidth) (d : Bits N₁.outputWidth)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre post : Transcript)
    (positive : 0 < ∑ x, firstOpenWeight N₁ (cut := cut) f y g t d Q pre x) :
    Root.collision (policyReceiver Q N₂.challenges N₂.outputWidth 0 post 1)
      (labelPrior N₂ (InterleavedHiding.push e (normalize (firstOpenWeight N₁ (cut := cut) f y g t d Q pre)))) ≤
        weakRate N₂.outputWidth := by
  have heavy := firstOpenWeight_heavy N₁ f y g t d Q pre positive
  rw [firstPosterior N₁ f y heavy g t d Q pre positive]
  exact sourceSecondFiber N₂ f y e range heavy outPos width Q post

private theorem sqrt_pow_product (k n : ℕ) :
    (Real.sqrt ((2 : ℝ)^k))^n = Real.sqrt ((2 : ℝ)^(n*k)) := by
  rw [Nat.mul_comm, pow_mul]
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ)^k)^n), ih]

private theorem patternBound {I : Type} [Fintype I] (chosen : I → Bool) {k a r : ℕ}
    (many : r ≤ (Finset.univ.filter fun i => chosen i = true).card) (slack : a+3 ≤ r*(k-1)) :
    (∏ i, if chosen i = true then weakRate k else 1) ≤ (Real.sqrt (8 * (2 : ℝ)^a))⁻¹ := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, weakRate, inv_pow, sqrt_pow_product]
  have power : 8 * (2 : ℝ)^a = (2 : ℝ)^(a+3) := by rw [pow_add]; ring
  rw [power]
  exact sqrt_inverse_pow_antitone (slack.trans (Nat.mul_le_mul_right (k-1) many))

/-- For a fixed membership pattern, the actual interleaved child law is
fed to the native parent hash. Only selected children need the inductive
weak bound, and the original weights of aborted paths are retained. -/
theorem parentBound {I X M : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype M] [Nonempty M]
    {k r : ℕ} (N : NodeSpec) (outPos : 0 < N.outputWidth)
    (flatten : (I → Bits k) ≃ Bits N.inputWidth)
    {s : I → InterleavedHiding.Protocol X (Bits k) M} (children : InterleavedHiding.Run s)
    (hc : children.valid) (p : I → X → ℝ) (chosen : I → Bool)
    (many : r ≤ (Finset.univ.filter fun i => chosen i = true).card)
    (slack : N.hashWidth+3 ≤ r*(k-1))
    (standalone : ∀ i g, (s i).Attains (p i) g → g ≤ if chosen i = true then weakRate k else 1)
    (nonneg : ∀ v z, 0 ≤ children.joint p v z)
    (mass : ∑ v, ∑ z, children.joint p v z ≤ 1)
    (R : children.Path → Root.Receiver N.challenges N.outputWidth) (valid : ∀ v, Root.valid (R v)) :
    (∑ v, Root.collision (R v) (labelPrior N (fun x => children.joint p v (flatten.symm x)))) ≤
      weakRate N.outputWidth := by
  let law v := fun x => children.joint p v (flatten.symm x)
  have moved (v : children.Path) : (∑ x, law v x) = ∑ z, children.joint p v z :=
    flatten.symm.sum_comp (children.joint p v)
  have normMoved (v : children.Path) : sqrtCollision (law v) = sqrtCollision (children.joint p v) :=
    congrArg Real.sqrt (flatten.symm.sum_comp (fun z => children.joint p v z ^ 2))
  have norm : (∑ v, sqrtCollision (law v)) ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹ := by
    simp only [normMoved]
    exact (children.collision_le_product hc p _ standalone).trans (patternBound chosen many slack)
  have bound := nodeBound N law (fun v x => nonneg v (flatten.symm x))
    (by simpa only [moved] using mass) norm R valid
  exact bound.trans_eq (rate_eq outPos)

/-- The Euclidean collision norm of the original probability mixture is
at most the weighted sum of the conditional collision norms. -/
theorem mixtureNorm {Θ X : Type} [Fintype Θ] [Fintype X]
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (p : Θ → X → ℝ) :
    sqrtCollision (fun x => ∑ θ, w θ * p θ x) ≤ ∑ θ, w θ * sqrtCollision (p θ) := by
  have add_le (a b : X → ℝ) : sqrtCollision (fun x => a x + b x) ≤ sqrtCollision a + sqrtCollision b := by
    unfold sqrtCollision
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X) a b
    have scalar (x : X) : (a x + b x)^2 = a x^2 + b x^2 + 2 * (a x*b x) := by ring
    simp only [scalar, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith only [cs]
  have sum_le (s : Finset Θ) :
      sqrtCollision (fun x => ∑ θ ∈ s, w θ * p θ x) ≤ ∑ θ ∈ s, w θ * sqrtCollision (p θ) := by
    induction s using Finset.induction_on with
    | empty => simp [sqrtCollision]
    | insert θ s out ih =>
      simp only [Finset.sum_insert out]
      exact (add_le _ _).trans (add_le_add
        ((InterleavedHiding.Run.sqrtCollision_mul (w θ) (hw θ) (p θ)).le) ih)
  exact sum_le Finset.univ

/-- Averaging original-weight membership patterns preserves the private
output bound. An earlier abort may make the retained weights subnormalized. -/
theorem mixtureCollision {Θ V X : Type} [Fintype Θ] [Fintype V] [Fintype X]
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (mass : ∑ θ, w θ ≤ 1) (p : Θ → V → X → ℝ)
    {a : ℝ} (nonneg : 0 ≤ a) (perPattern : ∀ θ, (∑ v, sqrtCollision (p θ v)) ≤ a) :
    (∑ v, sqrtCollision (fun x => ∑ θ, w θ * p θ v x)) ≤ a := by
  calc
    _ ≤ ∑ v, ∑ θ, w θ * sqrtCollision (p θ v) :=
      Finset.sum_le_sum fun v _ => mixtureNorm w hw (fun θ => p θ v)
    _ = ∑ θ, w θ * ∑ v, sqrtCollision (p θ v) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ θ, w θ * a := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (perPattern θ) (hw θ)
    _ ≤ a := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left nonneg mass

/-- The first opening of a parent fixes its child outputs as well as its
own seed and transcript. The local native parent completion weight is then
a common scalar on the compatible child tapes. -/
def parentOpeningWeight {I X : Type} [Fintype I] {k : ℕ} (N : NodeSpec)
    (flatten : (I → Bits k) ≃ Bits N.inputWidth) (fixed : I → Bits k)
    (g : Bits N.seedWidth) (t : PublicTranscript N.challenges N.outputWidth) (d : Bits N.outputWidth)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (openedChild : I → X → ℝ) (x : I → X) : ℝ :=
  (if N.localRun (flatten fixed) g (exchanges 0 t) = .complete t ∧
      privateIndex (m := N.challenges) (N.label (flatten fixed) g) = d then
    wireMass Q pre (exchanges 0 t) / Fintype.card (Bits N.seedWidth)
   else 0) * ∏ i, openedChild i (x i)

private theorem normalize_product {I X : Type} [Fintype I] [Fintype X] (a : ℝ) (p : I → X → ℝ)
    (positive : 0 < ∑ x : I → X, a * ∏ i, p i (x i)) (x : I → X) :
    normalize (fun y : I → X => a * ∏ i, p i (y i)) x = ∏ i, normalize (p i) (x i) := by
  unfold normalize
  rw [← Finset.mul_sum, ← Fintype.prod_sum] at positive ⊢
  rw [Finset.prod_div_distrib, mul_div_mul_left _ _ (left_ne_zero_of_mul positive.ne')]

theorem parentOpeningPosterior {I X : Type} [Fintype I] [Fintype X] {k : ℕ} (N : NodeSpec)
    (flatten : (I → Bits k) ≃ Bits N.inputWidth) (fixed : I → Bits k)
    (g : Bits N.seedWidth) (t : PublicTranscript N.challenges N.outputWidth) (d : Bits N.outputWidth)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) (openedChild : I → X → ℝ)
    (positive : 0 < ∑ x, parentOpeningWeight N flatten fixed g t d Q pre openedChild x) (x : I → X) :
    normalize (parentOpeningWeight N flatten fixed g t d Q pre openedChild) x =
      ∏ i, normalize (openedChild i) (x i) :=
  normalize_product _ _ positive x

end
end OwfCommit.NativeNodeHiding
