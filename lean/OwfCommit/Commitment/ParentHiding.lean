import OwfCommit.Trees.ThresholdParameters
import OwfCommit.Trees.NativeSubtreeHiding

/-!
# Weak hiding at a parent with seven children

The conditional distribution at the parent is assembled from its seven child
distributions. The threshold for the parent depends on the selected source bucket and
the levels below it.
-/
namespace OwfCommit.ParentHiding

open NativeHonestTree NativeNodeHiding NativeRootHiding ThresholdParameters
open InterleavedHiding InteractiveHashing SeededTreeHiding ClassicalInteraction
open scoped BigOperators Classical
noncomputable section

def threshold (j : Fin 7) (second : Bool) : ℕ := if second then 7-j.val else j.val+1

def mark (s : Overlap.Level) (second : Bool) : s.Carrier → Bool :=
  if second then s.second else s.first

theorem parent_membership (s : Overlap.Level) (j : Fin 7) (second : Bool)
    (x : Fin 7 → s.Carrier) :
    mark (s.parent j) second x = true ↔ threshold j second ≤ successes (fun i => mark s second (x i)) := by
  have counts (b : s.Carrier → Bool) : Overlap.tupleCount b x = successes (fun i => b (x i)) := by
    unfold Overlap.tupleCount successes
    calc
      _ = ∑ i : Fin 7, if b (x i) = true then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun i _ => by cases b (x i) <;> rfl
      _ = _ := Finset.sum_boole (R := ℕ) _ _
  cases second <;> simp [mark, Overlap.Level.parent, Overlap.parentFirst,
    Overlap.parentSecond, threshold, counts, Nat.succ_le_iff]

theorem hash_slack (n level : ℕ) (j : Fin 7) (second : Bool) :
    (internal n level j second).hashWidth + 3 = threshold j second * (output n level-1) := by
  have hp : 0 < threshold j second := by
    have hj := j.isLt
    cases second <;> simp [threshold]
  have ho : 3 ≤ output n level-1 := by
    have hk := k_min n
    unfold output
    omega
  have h := (Nat.le_mul_of_pos_left (output n level-1) hp)
  change threshold j second * (output n level-1) - 3 + 3 = _
  exact Nat.sub_add_cancel (ho.trans h)

/-- Start with the distribution at the selected source bucket and apply the thresholds up to
the requested level. -/
def selectedLevel {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (level : ℕ) :=
  (Overlap.sourceLevel f A.bucket).follow (A.thresholds.take level)

theorem selectedLevel_succ {n d roots level : ℕ} {f : Bits n → Bits d}
    (A : TreeThresholds f (depth n)) (inRange : level < depth n) :
    selectedLevel A (level+1) =
      (selectedLevel A level).parent ((selected A roots).2.1 ⟨level,inRange⟩) := by
  have h : level < A.thresholds.length := by simpa only [A.length_eq] using inRange
  change List.foldl Overlap.Level.parent (Overlap.sourceLevel f A.bucket) (A.thresholds.take (level+1)) = _
  rw [List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

theorem selected_internal {n d roots level : ℕ} {f : Bits n → Bits d}
    (A : TreeThresholds f (depth n)) (normal : output n 0 < n) (inRange : level < depth n) :
    let j := (selected A roots).2.1 ⟨level,inRange⟩
    widths d (selected A roots) normal (level+1) = (internal n level j false, internal n level j true) := by
  simp [widths, inRange]

/-- Independent private coins are carried along without changing level membership. -/
def productPrior (a : Overlap.Level) (aux : ℕ) (_ : Fin 7) (x : a.Carrier × Bits aux) : ℝ :=
  a.weight x.1 / Fintype.card (Bits aux)

theorem productPrior_nonneg (a : Overlap.Level) (valid : a.Valid) (aux : ℕ) (i : Fin 7)
    (x : a.Carrier × Bits aux) : 0 ≤ productPrior a aux i x :=
  div_nonneg (valid.nonneg x.1) (Nat.cast_nonneg _)

theorem productPrior_total (a : Overlap.Level) (valid : a.Valid) (aux : ℕ) (i : Fin 7) :
    (∑ x, productPrior a aux i x) = 1 := by
  rw [Fintype.sum_prod_type]
  have hc : (Fintype.card (Bits aux) : ℝ) ≠ 0 := by simp
  simpa [productPrior, nsmul_eq_mul, mul_div_cancel₀, hc, mul_comm] using valid.total

section Priors

variable {X : Type} [Fintype X]

abbrev Pattern := Fin 7 → Bool

def childSlice (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) : X → ℝ :=
  restrict (m i) b (p i)

def childMass (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) : ℝ :=
  ∑ x, childSlice p m i b x

def childPrior (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) : X → ℝ :=
  normalize (childSlice p m i b)

omit [Fintype X] in
private theorem slice_nonneg (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) (x : X) : 0 ≤ childSlice p m i b x := by
  unfold childSlice restrict
  split_ifs <;> simp [hp]

private theorem childMass_nonneg (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) : 0 ≤ childMass p m i b :=
  Finset.sum_nonneg fun x _ => slice_nonneg p hp m i b x

theorem childPrior_nonneg (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) (x : X) : 0 ≤ childPrior p m i b x :=
  div_nonneg (slice_nonneg p hp m i b x) (childMass_nonneg p hp m i b)

theorem childPrior_mass (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) :
    (∑ x, childPrior p m i b x) ≤ 1 := by
  change (∑ x, childSlice p m i b x / childMass p m i b) ≤ 1
  rw [← Finset.sum_div]
  change childMass p m i b / childMass p m i b ≤ 1
  by_cases h : childMass p m i b = 0 <;> simp [h]

private theorem childPrior_factor (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) (x : X) :
    childMass p m i b * childPrior p m i b x = childSlice p m i b x := by
  change childMass p m i b * (childSlice p m i b x / childMass p m i b) = _
  by_cases h : childMass p m i b = 0
  · have hx := Finset.single_le_sum (f := childSlice p m i b)
      (fun y _ => slice_nonneg p hp m i b y) (Finset.mem_univ x)
    rw [show ∑ y, childSlice p m i b y = 0 from h] at hx
    rw [h, zero_mul, le_antisymm hx (slice_nonneg p hp m i b x)]
  · field_simp

def patternMass (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (b : Pattern) : ℝ :=
  ∏ i, childMass p m i (b i)

theorem patternMass_nonneg (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (b : Pattern) : 0 ≤ patternMass p m b :=
  Finset.prod_nonneg fun i _ => childMass_nonneg p hp m i (b i)

omit [Fintype X] in
private theorem patternSlice_eq (p : Fin 7 → X → ℝ)
    (m : Fin 7 → X → Bool) (b : Pattern) (x : Fin 7 → X) :
    (∏ i, childSlice p m i (b i) (x i)) =
      if (fun i => m i (x i)) = b then ∏ i, p i (x i) else 0 := by
  simp only [childSlice, restrict]
  split_ifs with h
  · simp only [congrFun h, ite_true]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem patternPrior_factor (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (b : Pattern) (x : Fin 7 → X) :
    patternMass p m b * (∏ i, childPrior p m i (b i) (x i)) =
      if (fun i => m i (x i)) = b then ∏ i, p i (x i) else 0 := by
  rw [patternMass, ← Finset.prod_mul_distrib]
  simp_rw [childPrior_factor p hp, patternSlice_eq]

def eventMass (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (r : ℕ) : ℝ :=
  ∑ b : Pattern, if r ≤ successes b then patternMass p m b else 0

def eventWeight (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (r : ℕ) (b : Pattern) : ℝ :=
  (if r ≤ successes b then patternMass p m b else 0) / eventMass p m r

theorem eventWeight_nonneg (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (r : ℕ) (b : Pattern) : 0 ≤ eventWeight p m r b := by
  have num (b : Pattern) : 0 ≤ (if r ≤ successes b then patternMass p m b else 0) := by
    split_ifs <;> simp [patternMass_nonneg p hp]
  exact div_nonneg (num b) (Finset.sum_nonneg fun a _ => num a)

theorem eventWeight_sum (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (r : ℕ) :
    (∑ b, eventWeight p m r b) ≤ 1 := by
  simp only [eventWeight, ← Finset.sum_div]
  change eventMass p m r / eventMass p m r ≤ 1
  by_cases h : eventMass p m r = 0 <;> simp [h]

theorem eventPrior_eq (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (m : Fin 7 → X → Bool) (r : ℕ) (x : Fin 7 → X) :
    (∑ b, eventWeight p m r b * ∏ i, childPrior p m i (b i) (x i)) =
      (if r ≤ successes (fun i => m i (x i)) then ∏ i, p i (x i) else 0) / eventMass p m r := by
  simp only [eventWeight, div_mul_eq_mul_div, ← Finset.sum_div, ite_mul, zero_mul, patternPrior_factor p hp]
  rw [Finset.sum_eq_single (fun i => m i (x i))]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem eventMass_eq (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (r : ℕ) :
    eventMass p m r = ∑ x : Fin 7 → X,
      if r ≤ successes (fun i => m i (x i)) then ∏ i, p i (x i) else 0 := by
  simp only [eventMass, patternMass, childMass, Fintype.prod_sum, patternSlice_eq, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (fun i => m i (x i))]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

/-- The normalized mixture is the original product prior restricted to the actual level event. -/
theorem level_prior_eq {s : Overlap.Level} (j : Fin 7) (second : Bool)
    (read : Fin 7 → X → s.Carrier) (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (x : Fin 7 → X) :
    (∑ b, eventWeight p (fun i a => mark s second (read i a)) (threshold j second) b *
      ∏ i, childPrior p (fun i a => mark s second (read i a)) i (b i) (x i)) =
      normalize (fun y : Fin 7 → X =>
        if mark (s.parent j) second (fun i => read i (y i)) then ∏ i, p i (y i) else 0) x := by
  rw [eventPrior_eq p hp, eventMass_eq]
  simp only [NativeNodeHiding.normalize, parent_membership]

end Priors

section Parent

variable {X M : Type} [Fintype X] [Fintype M] [Nonempty M]
variable {n level : ℕ} (j : Fin 7) (second : Bool)
variable {s : Fin 7 → Protocol X (Bits (output n level)) M} (children : Run s)

local notation "N" => internal n level j second

def patternLaw (R : children.Path → Root.Receiver (N).challenges (N).outputWidth)
    (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (b : Pattern)
    (a : (children.Path × PublicTranscript (N).challenges (N).outputWidth) × Bits (N).outputWidth) : ℝ :=
  Root.output R (fun vz => labelPrior N
    (fun x => children.joint (fun i => childPrior p m i (b i)) vz.1 (NativeTargetHash.pack.symm x)) vz.2) a

def parentLaw (R : children.Path → Root.Receiver (N).challenges (N).outputWidth)
    (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool)
    (a : (children.Path × PublicTranscript (N).challenges (N).outputWidth) × Bits (N).outputWidth) : ℝ :=
  ∑ b, eventWeight p m (threshold j second) b * patternLaw j second children R p m b a

/-- The mixture ranges over the entire parent event and includes the receiver's abort mass
through the child and parent transitions. The only induction premise is the selected child bound. -/
theorem parent_bound (hc : children.valid)
    (R : children.Path → Root.Receiver (N).challenges (N).outputWidth) (valid : ∀ v, Root.valid (R v))
    (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (m : Fin 7 → X → Bool)
    (selected : ∀ i g, (s i).Attains (childPrior p m i true) g → g ≤ weakRate (output n level)) :
    (∑ v : children.Path × PublicTranscript (N).challenges (N).outputWidth,
      sqrtCollision (fun d => parentLaw j second children R p m (v,d))) ≤ weakRate (N).outputWidth := by
  have norm (b : Pattern) (hb : threshold j second ≤ successes b) :
      (∑ v : children.Path × PublicTranscript (N).challenges (N).outputWidth,
        sqrtCollision (fun d => patternLaw j second children R p m b (v,d))) ≤ weakRate (N).outputWidth := by
    rw [Fintype.sum_prod_type]
    let q (i : Fin 7) := childPrior p m i (b i)
    have nn : ∀ i x, 0 ≤ q i x := fun i => childPrior_nonneg p hp m i (b i)
    have mass : (∑ v, ∑ z, children.joint q v z) ≤ 1 :=
      (joint_mass children hc q nn).trans (Finset.prod_le_one₀
        (fun i _ => Finset.sum_nonneg fun x _ => nn i x) (fun i _ => childPrior_mass p m i (b i)))
    have localBound (i : Fin 7) (g : ℝ) (sc : (s i).Attains (q i) g) :
        g ≤ if b i = true then weakRate (output n level) else 1 := by
      cases h : b i
      · simpa only [h, Bool.false_eq_true, ite_false] using
          (score_le_mass sc (nn i)).trans (childPrior_mass p m i (b i))
      · simpa only [h, ite_true] using selected i g (by simpa only [q, h] using sc)
    exact parentBound N (output_pos n (level+1)) NativeTargetHash.pack children hc q b hb
      (hash_slack n level j second).le localBound (joint_nonneg children q nn) mass R valid
  let base (b : Pattern) (v : children.Path × PublicTranscript (N).challenges (N).outputWidth)
      (d : Bits (N).outputWidth) :=
    if threshold j second ≤ successes b then patternLaw j second children R p m b (v,d) else 0
  have replace (b : Pattern) (v : children.Path × PublicTranscript (N).challenges (N).outputWidth)
      (d : Bits (N).outputWidth) :
      eventWeight p m (threshold j second) b * patternLaw j second children R p m b (v,d) =
        eventWeight p m (threshold j second) b * base b v d := by
    by_cases h : threshold j second ≤ successes b <;> simp [base, eventWeight, h]
  simp only [parentLaw, replace]
  apply mixtureCollision (eventWeight p m (threshold j second)) (eventWeight_nonneg p hp m _)
    (eventWeight_sum p m _) base (by unfold weakRate; positivity)
  intro b
  by_cases h : threshold j second ≤ successes b
  · simpa only [base, h, ite_true] using norm b h
  · simpa [base, h, sqrtCollision] using (show 0 ≤ weakRate (N).outputWidth by unfold weakRate; positivity)

end Parent

section Wire

open NativeSubtreeHiding

variable {X M : Type} [Fintype X] [Fintype M] [Nonempty M]
variable {n level : ℕ} (j : Fin 7) (second : Bool)
variable {messages : Finset Message} (Q : ReplyPolicy messages)

local notation "N" => internal n level j second

/-- The completed part of the actual native parent wire for one fixed private child tuple. -/
def finishAtom (pre : Transcript) (z : Fin 7 → Bits (output n level))
    (t : PublicTranscript (N).challenges (N).outputWidth) (d : Bits (N).outputWidth) : ℝ :=
  wireMass Q pre (exchanges 0 t) * ∑ seed : Bits (N).seedWidth,
    if (N).localRun (NativeTargetHash.pack z) seed (exchanges 0 t) = .complete t ∧
      privateIndex (m := (N).challenges) ((N).label (NativeTargetHash.pack z) seed) = d
    then (Fintype.card (Bits (N).seedWidth) : ℝ)⁻¹ else 0

omit [Fintype M] [Nonempty M] in
private theorem patternLaw_wire {s : Fin 7 → Protocol X (Bits (output n level)) M}
    (C : Scheduled.Compiled s) (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool)
    (b : Pattern) (u : C.run.Path)
    (t : PublicTranscript (N).challenges (N).outputWidth) (d : Bits (N).outputWidth) :
    patternLaw j second C.run (fun v => policyReceiver Q (N).challenges (N).outputWidth 0 (C.view v) 1)
      p m b ((u,t),d) = ∑ z, C.run.joint (fun i => childPrior p m i (b i)) u z *
        finishAtom j second Q (C.view u) z t d := by
  let w := C.run.joint (fun i => childPrior p m i (b i)) u
  change Root.weight (policyReceiver Q (N).challenges (N).outputWidth 0 (C.view u) 1) t *
    labelPrior (N) (fun x => w (NativeTargetHash.pack.symm x)) (lookup t d) = _
  rw [nativeFiber (N) (fun x => w (NativeTargetHash.pack.symm x)) Q (C.view u) t d]
  let f (x : Bits (7 * output n level)) := ∑ seed : Bits (N).seedWidth,
    if (N).localRun x seed (exchanges 0 t) = .complete t ∧
      privateIndex (m := (N).challenges) ((N).label x seed) = d
    then w (NativeTargetHash.pack.symm x) / Fintype.card (Bits (N).seedWidth) else 0
  change wireMass Q (C.view u) (exchanges 0 t) * (∑ x, f x) = _
  rw [← (NativeTargetHash.pack (m := 7) (d := output n level)).sum_comp f]
  dsimp only [f, Function.comp_def]
  simp only [Equiv.symm_apply_apply, finishAtom, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun seed _ => by
    split_ifs <;> simp [w, div_eq_mul_inv, mul_left_comm]

omit [Nonempty M] in
/-- After forgetting the auxiliary path representation, the collision law is the exact
native completed-wire law starting with the original product tapes on the parent event. -/
theorem scheduled_wire {s : Fin 7 → Protocol X (Bits (output n level)) M}
    (wire : M ↪ Message) (P : Scheduled s) (start : Transcript)
    (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) {a : Overlap.Level}
    (read : Fin 7 → X → a.Carrier)
    (t : PublicTranscript (N).challenges (N).outputWidth) (d : Bits (N).outputWidth)
    (test : Transcript → ℝ) :
    let table := ReplyTable.ofPolicy Q wire
    let C := P.compile table start
    let R := fun v => policyReceiver Q (N).challenges (N).outputWidth 0 (C.view v) 1
    (∑ u, parentLaw j second C.run R p (fun i x => mark a second (read i x)) ((u,t),d) *
      test (C.view u ++ exchanges 0 t)) =
      ∑ x : Fin 7 → X, normalize (fun y : Fin 7 → X =>
          if mark (a.parent j) second (fun i => read i (y i)) then ∏ i, p i (y i) else 0) x *
        P.replay table x (fun pre z => finishAtom j second Q pre z t d * test (pre ++ exchanges 0 t)) start := by
  dsimp only
  let table := ReplyTable.ofPolicy Q wire
  let C := P.compile table start
  let R := fun v => policyReceiver Q (N).challenges (N).outputWidth 0 (C.view v) 1
  let m := fun i x => mark a second (read i x)
  let score pre z := finishAtom j second Q pre z t d * test (pre ++ exchanges 0 t)
  change (∑ u, parentLaw j second C.run R p m ((u,t),d) * test (C.view u ++ exchanges 0 t)) = _
  have pat (b : Pattern) :
      (∑ u, patternLaw j second C.run R p m b ((u,t),d) * test (C.view u ++ exchanges 0 t)) =
        C.test (fun i => childPrior p m i (b i)) score := by
    unfold Scheduled.Compiled.test
    simp only [R, patternLaw_wire, Finset.sum_mul, score, mul_assoc]
  calc
    _ = ∑ b, eventWeight p m (threshold j second) b * C.test (fun i => childPrior p m i (b i)) score := by
      simp only [parentLaw, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have thisPat (b : Pattern) := pat b
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, thisPat b]
    _ = _ := by
      simp only [C, Scheduled.compile_test, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      change _ = NativeNodeHiding.normalize (fun y : Fin 7 → X =>
        if mark (a.parent j) second (fun i => read i (y i)) then ∏ i, p i (y i) else 0) x *
        P.replay table x score start
      rw [← level_prior_eq j second read p hp x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring

/-- The bound holds for replay with the actual receiver's conditional reply probabilities. -/
theorem scheduled_bound {s : Fin 7 → Protocol X (Bits (output n level)) M}
    (wire : M ↪ Message) (P : Scheduled s) (start : Transcript)
    (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) {a : Overlap.Level}
    (read : Fin 7 → X → a.Carrier)
    (selected : ∀ i g, (s i).Attains (childPrior p (fun i x => mark a second (read i x)) i true) g →
      g ≤ weakRate (output n level)) :
    let C := P.compile (ReplyTable.ofPolicy Q wire) start
    let R := fun v => policyReceiver Q (N).challenges (N).outputWidth 0 (C.view v) 1
    (∑ v : C.run.Path × PublicTranscript (N).challenges (N).outputWidth,
      sqrtCollision (fun d => parentLaw j second C.run R p (fun i x => mark a second (read i x)) (v,d))) ≤
      weakRate (N).outputWidth := by
  dsimp only
  exact parent_bound j second _ (P.compile_valid (ReplyTable.ofPolicy Q wire) start) _
    (fun v => policyReceiver_valid Q _ _ _ _ 1 (by norm_num)) p hp _ selected

end Wire

section Opened

private theorem normalize_selected {Y : Type} [Fintype Y] (mem : Y → Prop) [DecidablePred mem] (w p : Y → ℝ)
    (positive : 0 < ∑ y, w y) (factor : ∀ y, NativeNodeHiding.normalize w y = p y) (x : Y) :
    NativeNodeHiding.normalize (fun y => if mem y then p y else 0) x =
      NativeNodeHiding.normalize (fun y => if mem y then w y else 0) x := by
  have common (y : Y) : (if mem y then p y else 0) =
      (if mem y then w y else 0) / ∑ z, w z := by
    rw [← factor y]
    by_cases h : mem y <;> simp [h, NativeNodeHiding.normalize]
  change (if mem x then p x else 0) / (∑ y, if mem y then p y else 0) = _
  simp only [common, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ positive.ne' _ _

theorem opened_child_prior {X : Type} [Fintype X] (opened : Fin 7 → X → ℝ)
    (m : Fin 7 → X → Bool) (i : Fin 7) (b : Bool) (positive : 0 < ∑ x, opened i x) (x : X) :
    childPrior (fun j => NativeNodeHiding.normalize (opened j)) m i b x =
      NativeNodeHiding.normalize (childSlice opened m i b) x := by
  unfold childPrior childSlice restrict
  exact @normalize_selected X _ (fun y => m i y = b) (fun y => Classical.propDecidable (m i y = b)) (opened i)
    (NativeNodeHiding.normalize (opened i)) positive (fun _ => rfl) x

variable {X : Type} [Fintype X] {n level : ℕ} (j : Fin 7)
variable {messages : Finset Message} (Q : ReplyPolicy messages)

local notation "F" => internal n level j false

/-- Fixing a complete first opening factors the remaining child tapes before
restricting to the second-phase parent membership event. -/
theorem opened_level_prior_eq {a : Overlap.Level} (read : Fin 7 → X → a.Carrier)
    (fixed : Fin 7 → Bits (output n level)) (seed : Bits (F).seedWidth)
    (t : PublicTranscript (F).challenges (F).outputWidth) (index : Bits (F).outputWidth)
    (pre : Transcript) (opened : Fin 7 → X → ℝ)
    (positive : 0 < ∑ x, parentOpeningWeight (F) (NativeTargetHash.pack (m := 7) (d := output n level)) fixed seed t index Q pre opened x)
    (x : Fin 7 → X) :
    NativeNodeHiding.normalize (fun y : Fin 7 → X =>
        if mark (a.parent j) true (fun i => read i (y i)) then
          ∏ i, NativeNodeHiding.normalize (opened i) (y i) else 0) x =
      NativeNodeHiding.normalize (fun y : Fin 7 → X =>
        if mark (a.parent j) true (fun i => read i (y i)) then
          parentOpeningWeight (F) (NativeTargetHash.pack (m := 7) (d := output n level)) fixed seed t index Q pre opened y else 0) x := by
  let pack := NativeTargetHash.pack (m := 7) (d := output n level)
  let w := parentOpeningWeight (F) pack fixed seed t index Q pre opened
  let regular : Fintype (Fin 7 → X) := inferInstance
  let finite : Fintype (Fin 7 → X) := @Pi.instFintype (Fin 7) (fun _ => X) (Classical.decEq _) _ (fun _ => inferInstance)
  have sameUniv : @Finset.univ _ finite = @Finset.univ _ regular := by
    ext y
    exact iff_of_true (@Finset.mem_univ _ finite y) (@Finset.mem_univ _ regular y)
  have priorPositive : 0 < ∑ y ∈ @Finset.univ _ finite, w y := by
    rw [sameUniv]
    exact positive
  have factors (y : Fin 7 → X) : @NativeNodeHiding.normalize _ regular w y =
      ∏ i, NativeNodeHiding.normalize (opened i) (y i) := by
    have result := parentOpeningPosterior (F) pack fixed seed t index Q pre opened priorPositive y
    simpa only [NativeNodeHiding.normalize, w, sameUniv] using result
  exact @normalize_selected _ regular (fun y => mark (a.parent j) true (fun i => read i (y i)) = true) _
    w (fun y => ∏ i, NativeNodeHiding.normalize (opened i) (y i)) positive factors x

end Opened

end
end OwfCommit.ParentHiding
