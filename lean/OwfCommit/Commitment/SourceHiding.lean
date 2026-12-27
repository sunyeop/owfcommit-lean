import OwfCommit.Trees.ThresholdParameters
import OwfCommit.Trees.NativeNodeHiding

/-!
# Weak hiding at the selected source

The analysis chooses a source bucket for the one-way function. Padding its images and
bounding the collision probabilities in each phase give the local hiding estimate.
-/
namespace OwfCommit.SourceHiding

open ClassicalInteraction InteractiveHashing NativeHonestTree NativeNodeHiding SeededTreeHiding
open ThresholdParameters
open scoped Classical

noncomputable section

/-- The typed input to the native node, obtained from the sender's actual
zero-padded wire word. -/
def zeroPad {m u : ℕ} (fit : m ≤ u) : Bits m ↪ Bits u where
  toFun x i := (pad u x).get (Fin.cast (pad_width fit x).symm i)
  inj' := by
    intro a b hab
    have word (x : Bits m) : List.ofFn (fun i : Fin u =>
        (pad u x).get (Fin.cast (pad_width fit x).symm i)) = pad u x := by
      simpa only [List.ofFn_get] using (List.ofFn_congr (pad_width fit x) (pad u x).get).symm
    have equal := congrArg List.ofFn hab
    rw [word, word] at equal
    have takePad (x : Bits m) : (pad u x).take m = List.ofFn x := by
      simpa only [pad, List.length_ofFn] using List.take_left (l₁ := List.ofFn x)
        (l₂ := List.replicate (u - m) false)
    have take := congrArg (List.take m) equal
    rw [takePad, takePad] at take
    simpa using congrArg (decodeBits m) take

@[simp] theorem decodeBits_pad {m u : ℕ} (fit : m ≤ u) (x : Bits m) :
    decodeBits u (pad u x) = some (zeroPad fit x) := by
  simp [decodeBits, pad_width fit, zeroPad]

abbrev paddedInput (n d : ℕ) : Bits n ↪ Bits (inputWidth n d) := zeroPad (Nat.le_max_left n d)
abbrev paddedValue (n d : ℕ) : Bits d ↪ Bits (inputWidth n d) := zeroPad (Nat.le_max_right n d)

def paddedImage {n d : ℕ} (f : Bits n → Bits d) (x : Bits n) : Bits (inputWidth n d) :=
  paddedValue n d (f x)

@[simp] theorem decodeBits_image_pad {n d : ℕ} (f : Bits n → Bits d) (x : Bits n) :
    decodeBits (inputWidth n d) (image f (pad (inputWidth n d) x)) = some (paddedImage f x) := by
  rw [image_pad]
  exact decodeBits_pad (Nat.le_max_right n d) _

@[simp] theorem paddedImage_eq_paddedValue {n d : ℕ} (f : Bits n → Bits d) (x : Bits n) (y : Bits d) :
    paddedImage f x = paddedValue n d y ↔ f x = y :=
  (paddedValue n d).injective.eq_iff

@[simp] theorem sourceFiber_padded {n d : ℕ} (f : Bits n → Bits d) (y : Bits d) :
    sourceFiber (paddedImage f) (paddedValue n d y) = sourceFiber f y := by
  ext x
  simp [sourceFiber]

@[simp] theorem imageMass_padded {n d : ℕ} (f : Bits n → Bits d) (y : Bits d) :
    SourceBucket.imageMass (paddedImage f) (paddedValue n d y) = SourceBucket.imageMass f y := by
  unfold SourceBucket.imageMass
  congr 1
  funext x
  exact propext (paddedImage_eq_paddedValue f x y)

theorem imageMass_off_padding {n d : ℕ} (f : Bits n → Bits d) (y : Bits (inputWidth n d))
    (off : y ∉ Set.range (paddedValue n d)) : SourceBucket.imageMass (paddedImage f) y = 0 := by
  have empty : ¬ ∃ x, paddedImage f x = y := fun ⟨x, hx⟩ => off ⟨f x, hx⟩
  simp only [not_exists] at empty
  simp [SourceBucket.imageMass, SourceBucket.uniformMass, empty]

@[simp] theorem first_padded {n d t : ℕ} (f : Bits n → Bits d) (x : Bits n) :
    SourceBucket.first (paddedImage f) t x ↔ SourceBucket.first f t x := by
  simp [SourceBucket.first, paddedImage]

@[simp] theorem second_padded {n d t : ℕ} (f : Bits n → Bits d) (x : Bits n) :
    SourceBucket.second (paddedImage f) t x ↔ SourceBucket.second f t x := by
  simp [SourceBucket.second, paddedImage]

theorem first_cover_padded {n d t : ℕ} (f : Bits n → Bits d) :
    coverSet (SourceBucket.first (paddedImage f) t) = coverSet (SourceBucket.first f t) := by
  ext x
  simp

private theorem second_cover_padded {n d t : ℕ} (f : Bits n → Bits d) :
    coverSet (SourceBucket.second (paddedImage f) t) = coverSet (SourceBucket.second f t) := by
  ext x
  simp

private theorem sourceLevel_overlap {n d t : ℕ} (f : Bits n → Bits d) :
    (Overlap.sourceLevel f t).overlap = SourceBucket.uniformMass
      (fun x => SourceBucket.first f t x ∧ SourceBucket.second f t x) := by
  rw [SourceBucket.uniformMass_eq_sum]
  unfold Overlap.Level.overlap Overlap.childMass
  dsimp [Overlap.sourceLevel]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hf : SourceBucket.first f t x <;> by_cases hs : SourceBucket.second f t x <;> simp [hf, hs]

theorem selected_overlap {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (normal : output n 0 < n) : 1 / (n : ℝ) ≤ SourceBucket.uniformMass
      (fun x => SourceBucket.first f A.bucket x ∧ SourceBucket.second f A.bucket x) := by
  have long : 14 ≤ n := by
    unfold output at normal
    have := k_min n
    omega
  have cap : 1 / (n : ℝ) ≤ 1 / 14 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast long)
  simpa only [pow_zero, List.take_zero, Overlap.Level.follow, List.foldl_nil, min_eq_left cap, sourceLevel_overlap] using
    (A.overlap 0 (Nat.zero_le _)).2

/-- The pair of source nodes from the public grid implementation. -/
abbrev source {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (phase : Bool) : NodeSpec :=
  NativeTreeProtocol.phaseNode phase (widths d (selected A N) normal 0)

private theorem selected_cut {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (N : ℕ) :
    (selected A N).1.val + 1 = A.bucket := Nat.sub_add_cancel A.positive

theorem first_width {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) :
    (source A N normal false).hashWidth = A.bucket - (2 * depth n + 4) := by
  change ((selected A N).1.val + 1) - (2 * depth n + 4) = _
  rw [selected_cut]

theorem second_width {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) :
    (source A N normal true).hashWidth = n - A.bucket - (2 * depth n + 4) := by
  change n - ((selected A N).1.val + 1) - (2 * depth n + 4) = _
  rw [selected_cut]

private theorem sum_push_score {X Y : Type} [Fintype X] [Fintype Y] (e : X → Y)
    (p : X → ℝ) (score : Y → ℝ) :
    (∑ y, InterleavedHiding.push e p y * score y) = ∑ x, p x * score (e x) := by
  simp only [InterleavedHiding.push, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (e x)]
  · simp
  · intro y _ neq
    simp [Ne.symm neq]
  · simp

/-- Mass of the complete native exchange and private index, originally
weighted on the unpadded source tapes and the node's fresh seed. -/
def sourceIndexMass {n : ℕ} (S : NodeSpec) (encode : Bits n → Bits S.inputWidth) (p : Bits n → ℝ)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (t : PublicTranscript S.challenges S.outputWidth) (d : Bits S.outputWidth) : ℝ :=
  wireMass Q pre (exchanges 0 t) * ∑ x : Bits n, ∑ g : Bits S.seedWidth,
    if S.localRun (encode x) g (exchanges 0 t) = .complete t ∧
      privateIndex (m := S.challenges) (S.label (encode x) g) = d
    then p x / Fintype.card (Bits S.seedWidth) else 0

theorem sourceIndexMass_eq {n : ℕ} (S : NodeSpec) (encode : Bits n → Bits S.inputWidth) (p : Bits n → ℝ)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (t : PublicTranscript S.challenges S.outputWidth) (d : Bits S.outputWidth) :
    sourceIndexMass S encode p Q pre t d =
      Root.weight (policyReceiver Q S.challenges S.outputWidth 0 pre 1) t *
        labelPrior S (InterleavedHiding.push encode p) (lookup t d) := by
  rw [nativeFiber, sourceIndexMass]
  apply congrArg (wireMass Q pre (exchanges 0 t) * ·)
  let score (y : Bits S.inputWidth) : ℝ := ∑ g : Bits S.seedWidth,
    if S.localRun y g (exchanges 0 t) = .complete t ∧ privateIndex (m := S.challenges) (S.label y g) = d
    then (Fintype.card (Bits S.seedWidth) : ℝ)⁻¹ else 0
  simpa only [score, Finset.mul_sum, mul_ite, mul_zero, ← div_eq_mul_inv] using
    (sum_push_score encode p score).symm

theorem sourceIndexCollision_eq {n : ℕ} (S : NodeSpec) (encode : Bits n → Bits S.inputWidth) (p : Bits n → ℝ)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) :
    (∑ t, sqrtCollision (sourceIndexMass S encode p Q pre t)) =
      Root.collision (policyReceiver Q S.challenges S.outputWidth 0 pre 1)
        (labelPrior S (InterleavedHiding.push encode p)) := by
  unfold Root.collision
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg sqrtCollision (funext (sourceIndexMass_eq S encode p Q pre t))

/-- Bound the collision term for the measured first-phase private index when the input is
uniform on the first cover of the one-way function. -/
theorem firstSourceCollision {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) :
    (∑ t, sqrtCollision (sourceIndexMass (source A N normal false) (paddedImage f)
      (uniformOn (coverSet (SourceBucket.first f A.bucket))) Q pre t)) ≤ weakRate (output n 0) := by
  have overlap := selected_overlap A normal
  have paddedOverlap : 1 / (n : ℝ) ≤ SourceBucket.uniformMass
      (fun x => SourceBucket.first (paddedImage f) A.bucket x ∧ SourceBucket.second (paddedImage f) A.bucket x) := by
    simpa only [first_padded, second_padded] using overlap
  have bound := sourceFirst (source A N normal false) (paddedImage f) (Nat.zero_lt_of_lt normal)
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n) (output_pos n 0) (first_width A N normal) paddedOverlap Q pre
  erw [sourceFirstPrior, first_cover_padded f (t := A.bucket)] at bound
  exact (sourceIndexCollision_eq (source A N normal false) (paddedImage f) _ Q pre).le.trans bound

/-- Readout of the actual first opening when the source was sampled from the
second cover. The opening records its image, fresh seed, exchange and index. -/
abbrev openingWeight {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (y : Bits (inputWidth n d)) (g : Bits (source A N normal false).seedWidth)
    (t : PublicTranscript (source A N normal false).challenges (output n 0)) (i : Bits (output n 0))
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) : Bits n → ℝ :=
  firstOpenWeight (source A N normal false) (cut := A.bucket) (paddedImage f) y g t i Q pre

theorem openingWeight_actual {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (y : Bits d) (g : Bits (source A N normal false).seedWidth)
    (t : PublicTranscript (source A N normal false).challenges (output n 0)) (i : Bits (output n 0))
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript) (x : Bits n) :
    openingWeight A N normal (paddedValue n d y) g t i Q pre x =
      if f x = y ∧ (source A N normal false).localRun (paddedImage f x) g (exchanges 0 t) = .complete t ∧
          privateIndex (m := (source A N normal false).challenges) ((source A N normal false).label (paddedImage f x) g) = i
      then (wireMass Q pre (exchanges 0 t) / Fintype.card (Bits (source A N normal false).seedWidth)) *
        uniformOn (coverSet (SourceBucket.second f A.bucket)) x else 0 := by
  unfold openingWeight
  erw [firstOpenWeight_actual, second_cover_padded f (t := A.bucket)]
  exact ite_cond_congr (propext (and_congr_left' (paddedImage_eq_paddedValue f x y)))

/-- A positive opening reveals an actual padded value, leaving a uniform
posterior on its original unpadded OWF fiber. -/
theorem openingPosterior {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (y : Bits (inputWidth n d)) (g : Bits (source A N normal false).seedWidth)
    (t : PublicTranscript (source A N normal false).challenges (output n 0)) (i : Bits (output n 0))
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (support : 0 < ∑ x, openingWeight A N normal y g t i Q pre x) :
    ∃ v : Bits d, y = paddedValue n d v ∧
      1 / (2 : ℝ)^A.bucket ≤ SourceBucket.imageMass f v ∧
      normalize (openingWeight A N normal y g t i Q pre) = uniformOn (sourceFiber f v) := by
  have heavy := firstOpenWeight_heavy (source A N normal false) (cut := A.bucket) (paddedImage f) y g t i Q pre support
  have on : y ∈ Set.range (paddedValue n d) := by
    by_contra off
    erw [imageMass_off_padding f y off] at heavy
    exact (not_le_of_gt (by positivity : 0 < 1 / (2 : ℝ)^A.bucket)) heavy
  obtain ⟨v, rfl⟩ := on
  refine ⟨v, rfl, (imageMass_padded f v) ▸ heavy, ?_⟩
  have posterior := firstPosterior (source A N normal false) (cut := A.bucket) (paddedImage f) _ heavy g t i Q pre support
  exact (sourceFiber_padded f v) ▸ posterior

/-- The measured second-phase private index for every positive complete
first opening and every subsequent receiver continuation. -/
theorem secondSourceCollision {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (y : Bits (inputWidth n d)) (g : Bits (source A N normal false).seedWidth)
    (t : PublicTranscript (source A N normal false).challenges (output n 0)) (i : Bits (output n 0))
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre post : Transcript)
    (support : 0 < ∑ x, openingWeight A N normal y g t i Q pre x) :
    (∑ t₂, sqrtCollision (sourceIndexMass (source A N normal true) (paddedInput n d)
      (normalize (openingWeight A N normal y g t i Q pre)) Q post t₂)) ≤ weakRate (output n 0) := by
  have bound := sourceSecond (source A N normal false) (source A N normal true) (paddedImage f)
    (paddedInput n d) y A.inRange (output_pos n 0) (second_width A N normal) g t i Q pre post support
  exact (sourceIndexCollision_eq (source A N normal true) (paddedInput n d) _ Q post).le.trans bound

end
end OwfCommit.SourceHiding
