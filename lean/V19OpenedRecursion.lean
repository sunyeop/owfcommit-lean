import V19RecursiveHiding
import V19PrefixHiding
import V19OpeningMembership

/-! Second-phase induction for a fixed locally compatible complete first opening. -/
namespace OwfCommit.V19OpenedRecursion

open ClassicalInteraction InteractiveHashing InterleavedHiding NativeHonestTree NativeNodeHiding
open NativeSubtreeHiding V19Parameters V19ParentHiding V19SourceHiding
open V19RecursiveHiding (thresholdAt overlapLevel)
open TwoPhaseCommitment (FirstTree)
open scoped Classical

noncomputable section

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

def Tape : ℕ → Type
  | 0 => Bits n × Bits (source A roots normal true).seedWidth
  | l+1 => (Fin 7 → Tape l) × Bits (internal n l (thresholdAt A l) true).seedWidth

set_option allowUnsafeReducibility true in
attribute [local reducible] Tape

@[instance_reducible] def tapeFinite : (l : ℕ) → Fintype (Tape A roots normal l)
  | 0 => inferInstanceAs (Fintype (Bits n × Bits (source A roots normal true).seedWidth))
  | l+1 =>
    letI := tapeFinite l
    inferInstanceAs (Fintype ((Fin 7 → Tape A roots normal l) × Bits (internal n l (thresholdAt A l) true).seedWidth))

instance (l : ℕ) : Fintype (Tape A roots normal l) := tapeFinite A roots normal l

structure NodeOpening (S : NodeSpec) where
  seed : Bits S.seedWidth
  wire : PublicTranscript S.challenges S.outputWidth
  index : Bits S.outputWidth
  preceding : Transcript

/-- A typed complete first opening. Each parent's child indices come from its
seven child openings. The preceding transcripts determine all local reply masses. -/
inductive Opening : ℕ → Type
  | leaf (image : Bits d) (node : NodeOpening (source A roots normal false)) : Opening 0
  | parent {l : ℕ} (children : Fin 7 → Opening l)
      (node : NodeOpening (internal n l (thresholdAt A l) false)) : Opening (l+1)

def Opening.index : {l : ℕ} → Opening A roots normal l → Bits (output n l)
  | _, .leaf _ node => node.index
  | _, .parent _ node => node.index

def secret : (l : ℕ) → Tape A roots normal l → (overlapLevel A l).Carrier
  | 0, x => x.1
  | l+1, x => fun i => secret l (x.1 i)

def member (l : ℕ) (x : Tape A roots normal l) : Bool :=
  mark (overlapLevel A l) true (secret A roots normal l x)

private def seeded {T S : Type} [Fintype S] (p : T → ℝ) (x : T × S) : ℝ :=
  p x.1 / Fintype.card S

private theorem seed_mass {T S : Type} [Fintype T] [Fintype S] [Nonempty S] (p : T → ℝ) :
    (∑ x : T × S, seeded p x) = ∑ x, p x := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [seeded, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ (p x) (by positivity)

private theorem seed_condition {T S : Type} [Fintype T] [Fintype S] [Nonempty S]
    (p : T → ℝ) (keep : T → Bool) :
    normalize (restrict (keep ∘ Prod.fst : T × S → Bool) true (seeded p)) = seeded (normalize (restrict keep true p)) := by
  have eq : restrict (keep ∘ Prod.fst : T × S → Bool) true (seeded p) = seeded (restrict keep true p) := by
    funext x
    by_cases h : keep x.1 = true <;> simp [restrict, seeded, h]
  rw [eq]
  funext x
  unfold NativeNodeHiding.normalize
  rw [seed_mass]
  exact div_right_comm _ _ _

private theorem wire_nonneg {messages : Finset Message} (Q : ReplyPolicy messages) (pre t : Transcript) :
    0 ≤ wireMass Q pre t := by
  induction t generalizing pre with
  | nil => exact zero_le_one
  | cons hd tl ih => exact mul_nonneg (replyMass_range Q pre hd.1 hd.2).1 (ih _)

variable {messages : Finset Message} (Q : ReplyPolicy messages)

private def sourceCoeff (y : Bits d) (node : NodeOpening (source A roots normal false)) : ℝ :=
  let S := source A roots normal false
  if S.label (paddedValue n d y) node.seed = lookup node.wire node.index then
    wireMass Q node.preceding (exchanges 0 node.wire) / Fintype.card (Bits S.seedWidth) / (2 : ℝ)^n
  else 0

/-- Likelihood of the local first source opening under the original uniform
secret and first seed. Light fibers are retained before conditioning. -/
def leafWeight (y : Bits d) (node : NodeOpening (source A roots normal false)) (x : Bits n) : ℝ :=
  if f x = y then sourceCoeff A roots normal Q y node else 0

theorem leafWeight_actual (y : Bits d) (node : NodeOpening (source A roots normal false)) (x : Bits n) :
    let S := source A roots normal false
    leafWeight A roots normal Q y node x =
      if f x = y ∧ S.localRun (paddedImage f x) node.seed (exchanges 0 node.wire) = .complete node.wire ∧
          privateIndex (m := S.challenges) (S.label (paddedImage f x) node.seed) = node.index
      then wireMass Q node.preceding (exchanges 0 node.wire) / Fintype.card (Bits S.seedWidth) / (2 : ℝ)^n
      else 0 := by
  dsimp only
  simp only [leafWeight, sourceCoeff]
  by_cases eq : f x = y
  · simp only [paddedImage, eq, ite_true, true_and]
    exact ite_cond_congr (propext (completed_iff (source A roots normal false) (paddedValue n d y)
      node.seed node.wire node.index).symm)
  · simp [eq]

private theorem sourceCoeff_nonneg (y : Bits d) (node : NodeOpening (source A roots normal false)) :
    0 ≤ sourceCoeff A roots normal Q y node := by
  dsimp only [sourceCoeff]
  split_ifs
  · exact div_nonneg (div_nonneg (wire_nonneg Q _ _) (Nat.cast_nonneg _)) (by positivity)
  · exact le_rfl

/-- Each first opening likelihood is multiplied by fresh independent phase-two seeds.
At a parent the local likelihood is the native completion weight of the recorded input tuple. -/
def opened : {l : ℕ} → Opening A roots normal l → Tape A roots normal l → ℝ
  | _, .leaf y node => seeded (leafWeight A roots normal Q y node)
  | l+1, .parent ch node => seeded (parentOpeningWeight (internal n l (thresholdAt A l) false)
      NativeTargetHash.pack (fun i => (ch i).index A roots normal) node.seed node.wire node.index
      Q node.preceding (fun i => opened (ch i)))

theorem opened_nonneg {l : ℕ} (o : Opening A roots normal l) (x : Tape A roots normal l) :
    0 ≤ opened A roots normal Q o x := by
  induction o with
  | leaf y node =>
    unfold opened seeded leafWeight
    exact div_nonneg (by split_ifs; exact sourceCoeff_nonneg A roots normal Q _ _; exact le_rfl) (Nat.cast_nonneg _)
  | parent ch node ih =>
    unfold opened seeded parentOpeningWeight
    exact div_nonneg (mul_nonneg (by split_ifs; exact div_nonneg (wire_nonneg Q _ _) (Nat.cast_nonneg _); exact le_rfl)
      (Finset.prod_nonneg fun i _ => ih i _)) (Nat.cast_nonneg _)

/-- Condition within the fixed opening on the actual second covering set. -/
def conditioned {l : ℕ} (o : Opening A roots normal l) : Tape A roots normal l → ℝ :=
  normalize (restrict (member A roots normal l) true (opened A roots normal Q o))

/-- The original source, including a light source, is exactly uniform on the
revealed unpadded fiber once its compatible complete opening has positive mass. -/
theorem leaf_posterior (y : Bits d) (node : NodeOpening (source A roots normal false))
    (positive : 0 < ∑ x, leafWeight A roots normal Q y node x) :
    normalize (leafWeight A roots normal Q y node) = uniformOn (sourceFiber f y) := by
  let c := sourceCoeff A roots normal Q y node
  have coeff : c ≠ 0 := by
    intro z
    simp [leafWeight, ← show c = sourceCoeff A roots normal Q y node from rfl, z] at positive
  have total : (∑ x, leafWeight A roots normal Q y node x) = (sourceFiber f y).card * c := by
    change (∑ x, if f x = y then c else 0) = _
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _x ∈ sourceFiber f y, c := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp [sourceFiber, coverSet]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  funext x
  unfold NativeNodeHiding.normalize
  rw [total]
  by_cases eq : f x = y
  · have card : ((sourceFiber f y).card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr ⟨x,(mem_coverSet x).2 eq⟩
    simp only [leafWeight, eq, ite_true, uniformOn, sourceFiber, mem_coverSet]
    change c / ((sourceFiber f y).card * c) = ((sourceFiber f y).card : ℝ)⁻¹
    field_simp
  · simp [leafWeight, uniformOn, sourceFiber, mem_coverSet, eq]

theorem conditioned_leaf (y : Bits d) (node : NodeOpening (source A roots normal false))
    (positive : 0 < ∑ x, opened A roots normal Q (.leaf y node) x) :
    conditioned A roots normal Q (.leaf y node) =
      if 1 / (2 : ℝ)^A.bucket ≤ SourceBucket.imageMass f y then
        V19SourceProtocol.seededPrior (source A roots normal true) (uniformOn (sourceFiber f y))
      else 0 := by
  let w := leafWeight A roots normal Q y node
  let keep : Bits n → Bool := (overlapLevel A 0).second
  change 0 < ∑ x : Bits n × Bits (source A roots normal true).seedWidth, seeded w x at positive
  rw [seed_mass] at positive
  change NativeNodeHiding.normalize (restrict (keep ∘ Prod.fst) true (seeded w)) = _
  erw [seed_condition (S := Bits (source A roots normal true).seedWidth) w keep]
  have member_eq (x : Bits n) : keep x = true ↔ SourceBucket.second f A.bucket x := by
    simp [keep, overlapLevel, Overlap.sourceLevel]
  by_cases heavy : 1 / (2 : ℝ)^A.bucket ≤ SourceBucket.imageMass f y
  · have weight : restrict keep true w = w := by
      funext x
      by_cases eq : f x = y
      · have yes : keep x = true := (member_eq x).2 (by simpa [SourceBucket.second, eq] using heavy)
        simp [restrict, yes]
      · simp [restrict, w, leafWeight, eq]
    rw [ite_eq_left heavy, weight, leaf_posterior A roots normal Q y node positive]
    rfl
  · have weight : restrict keep true w = 0 := by
      funext x
      by_cases eq : f x = y
      · have no : keep x ≠ true := fun yes => heavy (by simpa [SourceBucket.second, eq] using (member_eq x).1 yes)
        simp [restrict, no]
      · simp [restrict, w, leafWeight, eq]
    rw [ite_eq_right heavy, weight]
    funext x
    simp [seeded, NativeNodeHiding.normalize]

/-- Unseeded child-tuple likelihood under the fixed native parent first record. -/
def parentWeight {l : ℕ} (ch : Fin 7 → Opening A roots normal l)
    (node : NodeOpening (internal n l (thresholdAt A l) false)) : (Fin 7 → Tape A roots normal l) → ℝ :=
  parentOpeningWeight (internal n l (thresholdAt A l) false) NativeTargetHash.pack
    (fun i => (ch i).index A roots normal) node.seed node.wire node.index Q node.preceding
    (fun i => opened A roots normal Q (ch i))

private theorem parent_weight_positive {l : ℕ} (ch : Fin 7 → Opening A roots normal l)
    (node : NodeOpening (internal n l (thresholdAt A l) false))
    (positive : 0 < ∑ x, opened A roots normal Q (.parent ch node) x) :
    0 < ∑ x, parentWeight A roots normal Q ch node x := by
  change 0 < ∑ x : (Fin 7 → Tape A roots normal l) × Bits (internal n l (thresholdAt A l) true).seedWidth,
    seeded (parentWeight A roots normal Q ch node) x at positive
  rwa [seed_mass] at positive

theorem child_positive {l : ℕ} (ch : Fin 7 → Opening A roots normal l)
    (node : NodeOpening (internal n l (thresholdAt A l) false))
    (positive : 0 < ∑ x, opened A roots normal Q (.parent ch node) x) (i : Fin 7) :
    0 < ∑ x, opened A roots normal Q (ch i) x := by
  have h := parent_weight_positive A roots normal Q ch node positive
  unfold parentWeight parentOpeningWeight at h
  rw [← Finset.mul_sum, ← Fintype.prod_sum] at h
  have ne := right_ne_zero_of_mul h.ne'
  exact lt_of_le_of_ne (Finset.sum_nonneg fun x _ => opened_nonneg A roots normal Q (ch i) x)
    (fun hz => ne (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm))

/-- The normalized parent first-opening weights give the product child posterior
restricted to the actual second membership event and an independent parent seed. -/
theorem conditioned_parent {l : ℕ} (ch : Fin 7 → Opening A roots normal l)
    (node : NodeOpening (internal n l (thresholdAt A l) false))
    (positive : 0 < ∑ x, opened A roots normal Q (.parent ch node) x) :
    conditioned A roots normal Q (.parent ch node) =
      V19SubtreeStep.eventTape (n := n) (level := l) (thresholdAt A l) true
        (fun i => normalize (opened A roots normal Q (ch i))) (fun _ => member A roots normal l) := by
  let w := parentWeight A roots normal Q ch node
  let keep := fun x : Fin 7 → Tape A roots normal l =>
    mark ((overlapLevel A l).parent (thresholdAt A l)) true (fun i => secret A roots normal l (x i))
  change NativeNodeHiding.normalize (restrict (keep ∘ Prod.fst) true (seeded w)) = _
  rw [seed_condition]
  funext x
  change seeded (NativeNodeHiding.normalize (restrict keep true w)) x =
    V19SubtreeStep.eventTape (n := n) (level := l) (thresholdAt A l) true
      (fun i => NativeNodeHiding.normalize (opened A roots normal Q (ch i)))
      (fun _ y => mark (overlapLevel A l) true (secret A roots normal l y)) x
  rw [V19SubtreeStep.eventTape_level (read := fun _ => secret A roots normal l)]
  have factors := opened_level_prior_eq (thresholdAt A l) Q (fun _ => secret A roots normal l)
    (fun i => (ch i).index A roots normal) node.seed node.wire node.index node.preceding
    (fun i => opened A roots normal Q (ch i)) (parent_weight_positive A roots normal Q ch node positive) x.1
  unfold seeded
  rw [factors]
  have sliced : restrict keep true w = fun y => if keep y then w y else 0 := by
    funext y
    by_cases yes : keep y = true <;> simp [restrict, yes]
  rw [sliced]
  rfl

variable {bound : ℕ}

/-- Public second-phase visits for each selected subtree. -/
inductive Plan : (l : ℕ) → Protocol (Tape A roots normal l) (Bits (output n l)) (WireWord bound) → Type
  | leaf : Plan 0 (V19SourceProtocol.protocol A roots normal true bound)
  | parent {l : ℕ} (valid : l < depth n)
      {s : Fin 7 → Protocol (Tape A roots normal l) (Bits (output n l)) (WireWord bound)}
      (subtrees : ∀ i, Plan l (s i)) (visits : Scheduled s) :
      Plan (l+1) (V19SubtreeStep.compose (internal n l (thresholdAt A l) true) NativeTargetHash.pack visits)

private theorem seeded_push (S : NodeSpec) (encode : Bits n → Bits S.inputWidth) (p : Bits n → ℝ) :
    push (fun x : Bits n × Bits S.seedWidth => (encode x.1, x.2)) (V19SourceProtocol.seededPrior S p) =
      V19NodeProtocol.prior S (push encode p) := by
  funext target
  obtain ⟨y,g⟩ := target
  simp only [push, V19SourceProtocol.seededPrior, V19NodeProtocol.prior, Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single g]
  · by_cases eq : encode x = y <;> simp [eq]
  · intro seed _ ne
    simp [ne]
  · simp

private theorem source_attains (room : 1 ≤ bound) (y : Bits d)
    (heavy : 1 / (2 : ℝ)^A.bucket ≤ SourceBucket.imageMass f y) (g : ℝ)
    (h : (V19SourceProtocol.protocol A roots normal true bound).Attains
      (V19SourceProtocol.seededPrior (source A roots normal true) (uniformOn (sourceFiber f y))) g) :
    g ≤ weakRate (output n 0) := by
  let S := source A roots normal true
  let p := uniformOn (sourceFiber f y)
  obtain ⟨nn, mass, slack⟩ := sourceSecondFiberPrior_admissible S f y (paddedInput n d) A.inRange heavy
    (second_width A roots normal)
  exact V19NodeProtocol.nativeOn_attains room S (output_pos n 0) (push (paddedInput n d) p)
    nn mass slack _ _ (seeded_push S (paddedInput n d) p) g h

/-- The second-phase weak bound at every height, given the fixed locally
compatible first opening and original product tape likelihood. No internal
child collision estimate is an assumption. A measured-prefix application
must identify its posterior with this opening likelihood. -/
theorem second_attains (room : 1 ≤ bound) {l : ℕ}
    {P : Protocol (Tape A roots normal l) (Bits (output n l)) (WireWord bound)}
    (plan : Plan A roots normal l P) (o : Opening A roots normal l)
    (positive : 0 < ∑ x, opened A roots normal Q o x) (g : ℝ)
    (h : P.Attains (conditioned A roots normal Q o) g) : g ≤ weakRate (output n l) := by
  induction plan generalizing g with
  | leaf =>
    cases o with
    | leaf y node =>
      rw [conditioned_leaf A roots normal Q y node positive] at h
      by_cases heavy : 1 / (2 : ℝ)^A.bucket ≤ SourceBucket.imageMass f y
      · rw [ite_eq_left heavy] at h
        exact source_attains A roots normal room y heavy g h
      · rw [ite_eq_right heavy] at h
        have zero := NativeRootHiding.score_le_mass h (fun _ => le_rfl)
        exact (by simpa using zero : g ≤ 0).trans (by unfold weakRate; positivity)
  | @parent l valid s subtrees visits ih =>
    cases o with
    | parent ch node =>
      rw [conditioned_parent A roots normal Q ch node positive] at h
      apply V19SubtreeStep.attains_parent (thresholdAt A l) true room visits _
        (fun i x => div_nonneg (opened_nonneg A roots normal Q (ch i) x)
          (Finset.sum_nonneg fun z _ => opened_nonneg A roots normal Q (ch i) z)) _ _ g h
      intro i score attain
      have pos := child_positive A roots normal Q ch node positive i
      have child : childPrior (fun j => normalize (opened A roots normal Q (ch j)))
          (fun _ => member A roots normal l) i true = conditioned A roots normal Q (ch i) := by
        funext x
        exact opened_child_prior (fun j => opened A roots normal Q (ch j)) (fun _ => member A roots normal l)
          i true pos x
      change (s i).Attains (childPrior (fun j => NativeNodeHiding.normalize (opened A roots normal Q (ch j)))
        (fun _ => member A roots normal l) i true) score at attain
      rw [child] at attain
      exact ih i (ch i) pos score attain

/-- The opening alone determines whether its compatible secrets meet the cover. -/
def Opening.selected : {l : ℕ} → Opening A roots normal l → Bool
  | _, .leaf y _ => decide (1 / (2 : ℝ)^A.bucket ≤ SourceBucket.imageMass f y)
  | l+1, .parent ch _ => Overlap.parentSecond id (thresholdAt A l) (fun i => selected (ch i))

/-- Relate a typed opening to the publicly decoded subtree using its arity
and ordered padded source words. -/
def Opening.imagesAgree : {l : ℕ} → Opening A roots normal l → FirstTree → Prop
  | _, .leaf y _, .leaf _ w => w = pad (inputWidth n d) y
  | _, .parent ch _, .parent _ ar children =>
    ∃ same : ar = 7, ∀ i, imagesAgree (ch i) (children (Fin.cast same.symm i))
  | _, _, _ => False

private def readLevel : ℕ → FirstTree → Bool
  | 0 => V19OpeningMembership.sourceMember f A.bucket true
  | l+1 => V19OpeningMembership.parentMember true (thresholdAt A l) (readLevel l)

private theorem readLevel_opening {l : ℕ} (o : Opening A roots normal l) (w : FirstTree)
    (agrees : o.imagesAgree A roots normal w) : readLevel A l w = o.selected A roots normal := by
  induction o generalizing w with
  | leaf y node =>
    cases w with
    | parent => exact False.elim agrees
    | leaf record word =>
      have same : word = pad (inputWidth n d) y := agrees
      subst word
      have take : (pad (inputWidth n d) y).take d = List.ofFn y := by
        simpa only [pad, List.length_ofFn] using List.take_left (l₁ := List.ofFn y)
          (l₂ := List.replicate (inputWidth n d-d) false)
      simp [readLevel, V19OpeningMembership.sourceMember, take, Opening.selected]
  | @parent l ch node ih =>
    cases w with
    | leaf => exact False.elim agrees
    | parent record ar children =>
      obtain ⟨same, compatible⟩ := agrees
      subst ar
      change Overlap.parentSecond id (thresholdAt A l) (fun i => readLevel A l (children i)) =
        Overlap.parentSecond id (thresholdAt A l) (fun i => (ch i).selected A roots normal)
      exact congrArg (Overlap.parentSecond id (thresholdAt A l)) (funext fun i => ih i _ (compatible i))

private theorem follow_append (read : FirstTree → Bool) (xs ys : List (Fin 7)) :
    V19OpeningMembership.followMember true read (xs ++ ys) =
      V19OpeningMembership.followMember true (V19OpeningMembership.followMember true read xs) ys := by
  induction xs generalizing read with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem readLevel_thresholds (l : ℕ) (valid : l ≤ depth n) :
    readLevel A l = V19OpeningMembership.followMember true
      (V19OpeningMembership.sourceMember f A.bucket true) (A.thresholds.take l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have inList : l < A.thresholds.length := by rw [A.length_eq]; omega
    have selectedHere : thresholdAt A l = A.thresholds[l] := by
      simp [thresholdAt, List.getElem?_eq_getElem inList]
    rw [readLevel, ih (Nat.le_of_succ_le valid), List.take_succ_eq_append_getElem inList, follow_append, selectedHere]
    rfl

theorem childMember_eq_selected (o : Opening A roots normal (depth n)) (w : FirstTree)
    (agrees : o.imagesAgree A roots normal w) :
    V19OpeningMembership.childMember A true w = o.selected A roots normal := by
  have read := readLevel_thresholds A (depth n) le_rfl
  rw [List.take_of_length_le A.length_eq.le] at read
  exact (congrFun read w).symm.trans (readLevel_opening A roots normal o w agrees)

theorem rootPattern_eq_selected {count : ℕ} (record : HonestOpening.NodeRecord)
    (o : Fin count → Opening A roots normal (depth n)) (w : Fin count → FirstTree)
    (agrees : ∀ i, (o i).imagesAgree A roots normal (w i)) :
    V19OpeningMembership.rootPattern A true count (.parent record count w) =
      fun i => (o i).selected A roots normal := by
  change (if h : count = count then fun i => V19OpeningMembership.childMember A true (w (Fin.cast h i))
    else fun _ => false) = _
  rw [dite_eq_left rfl]
  funext i
  exact childMember_eq_selected A roots normal (o i) (w i) (agrees i)

theorem member_of_support {l : ℕ} (o : Opening A roots normal l) (x : Tape A roots normal l)
    (supported : opened A roots normal Q o x ≠ 0) :
    member A roots normal l x = o.selected A roots normal := by
  induction o with
  | leaf y node =>
    have same : f x.1 = y := by
      by_contra absent
      exact supported (by simp [opened, seeded, leafWeight, absent])
    change (overlapLevel A 0).second x.1 = _
    simp [Opening.selected, overlapLevel, Overlap.sourceLevel, SourceBucket.second, same]
  | @parent l ch node ih =>
    have support (i : Fin 7) : opened A roots normal Q (ch i) (x.1 i) ≠ 0 := by
      intro zero
      apply supported
      change seeded (parentWeight A roots normal Q ch node) x = 0
      unfold seeded parentWeight parentOpeningWeight
      rw [Finset.prod_eq_zero (Finset.mem_univ i) zero, mul_zero, zero_div]
    have bits : (fun i => member A roots normal l (x.1 i)) = fun i => (ch i).selected A roots normal :=
      funext fun i => ih i (x.1 i) (support i)
    change Overlap.parentSecond (member A roots normal l) (thresholdAt A l) x.1 =
      Overlap.parentSecond id (thresholdAt A l) (fun i => (ch i).selected A roots normal)
    change Overlap.parentSecond id (thresholdAt A l) (fun i => member A roots normal l (x.1 i)) = _
    rw [bits]

theorem conditioned_of_selected {l : ℕ} (o : Opening A roots normal l)
    (selected : o.selected A roots normal = true) :
    conditioned A roots normal Q o = NativeNodeHiding.normalize (opened A roots normal Q o) := by
  unfold conditioned
  congr 1
  funext x
  by_cases hs : opened A roots normal Q o x = 0
  · simp [restrict, hs]
  · simp [restrict, member_of_support A roots normal Q o x hs, selected]

private def castOutput {X M : Type} {a b : ℕ} (width : a = b)
    (P : Protocol X (Bits a) M) : Protocol X (Bits b) M := width ▸ P

private theorem castOutput_attains {X M : Type} [Fintype X] [Fintype M] [Nonempty M] {a b : ℕ}
    (width : a = b) (P : Protocol X (Bits a) M) (p : X → ℝ) (g : ℝ) :
    (castOutput width P).Attains p g ↔ P.Attains p g := by
  subst b
  rfl

structure FinalPlan (bound : ℕ) where
  opening : Opening A roots normal (depth n)
  protocol : Protocol (Tape A roots normal (depth n)) (Bits (output n (depth n))) (WireWord bound)
  plan : Plan A roots normal (depth n) protocol

def FinalPlan.child (P : FinalPlan A roots normal bound) :
    Protocol (Tape A roots normal (depth n)) (Bits (k n)) (WireWord bound) :=
  castOutput (final_output n) P.protocol

/-- The opening and second protocol plan of each root child, with the actual
public schedule of their second-phase visits. -/
structure RootSchedule (input : ℕ) where
  bound : ℕ
  room : 1 ≤ bound
  children : Fin (input+1) → FinalPlan A (input+1) normal bound
  visits : Scheduled (fun i => (children i).child A (input+1) normal)

variable {A roots normal}

/-- The supplied public prefix fixes the continuation policy. The caller
identifies the opened child posterior laws with those measured at this prefix
and matches each selected bit to its typed child's complete first opening. -/
def RootSchedule.localRun {input : ℕ} (P : RootSchedule A normal input) {secondMessages : Finset Message}
    (continuation : ReplyPolicy secondMessages) (start : Transcript) (pattern : Fin (input+1) → Bool)
    (positive : ∀ i, 0 < ∑ x, opened A (input+1) normal Q (P.children i).opening x)
    (marks : ∀ i, pattern i = true → (P.children i).opening.selected A (input+1) normal = true) :
    V19PrefixHiding.Local (n := n) pattern :=
  let table := ReplyTable.ofPolicy (SharedHiding.shiftPolicy continuation start) WireWord.wire
  let C := P.visits.compile table []
  let w := fun i => opened A (input+1) normal Q (P.children i).opening
  { X := Tape A (input+1) normal (depth n)
    M := WireWord P.bound
    tapes := fun i => NativeNodeHiding.normalize (w i)
    nonneg := fun i x => div_nonneg (opened_nonneg A (input+1) normal Q _ _)
      (Finset.sum_nonneg fun z _ => opened_nonneg A (input+1) normal Q _ z)
    mass := fun i => by
      change (∑ x, w i x / ∑ y, w i y) ≤ 1
      rw [← Finset.sum_div, div_self (positive i).ne']
    child := fun i => (P.children i).child A (input+1) normal
    run := C.run
    legal := P.visits.compile_valid table []
    trace := C.view
    selected := fun i chosen g h => by
      have law := conditioned_of_selected A (input+1) normal Q (P.children i).opening (marks i chosen)
      change ((P.children i).child A (input+1) normal).Attains
        (NativeNodeHiding.normalize (opened A (input+1) normal Q (P.children i).opening)) g at h
      rw [← law] at h
      have hh := (castOutput_attains (final_output n) (P.children i).protocol _ _).mp h
      simpa only [final_output] using
        second_attains A (input+1) normal Q P.room (P.children i).plan (P.children i).opening (positive i) g hh }

end
end OwfCommit.V19OpenedRecursion
