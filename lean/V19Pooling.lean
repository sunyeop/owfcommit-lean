import V19MeasuredSuffix

/-! Pool the actual measured completion rows over the disclosed first coins. -/
namespace OwfCommit.V19Pooling

open NativeHonestTree ClassicalInteraction SharedHiding TwoPhaseCommitment
open V19Parameters V19NativeDisclosures V19EarlyDisclosure V19PrefixHiding
open scoped ENNReal Classical BigOperators

noncomputable section

/-- Finite expectation against the original PMF masses. -/
def expect {X : Type} [Fintype X] (p : PMF X) (g : X → ℝ) : ℝ :=
  ∑ x, (p x).toReal * g x

theorem expect_bind {X Y : Type} [Fintype X] [Fintype Y] (p : PMF X) (q : X → PMF Y) (g : Y → ℝ) :
    expect (p.bind q) g = expect p (fun a => expect (q a) g) := by
  unfold expect
  simp only [PMF.bind_apply, tsum_fintype]
  simp_rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((q x).apply_ne_top _)),
    ENNReal.toReal_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem expect_uniform {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ) :
    expect (PMF.uniformOfFintype X) g = mean g := by
  simp only [expect, mean, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.mul_sum]

theorem expect_const {X : Type} [Fintype X] (p : PMF X) (c : ℝ) : expect p (fun _ => c) = c := by
  have total : (∑ x : X, p x) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  unfold expect
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), total, ENNReal.toReal_one, one_mul]

theorem expect_sum {X Y : Type} [Fintype X] [Fintype Y] (p : PMF X) (g : X → Y → ℝ) :
    expect p (fun x => ∑ y, g x y) = ∑ y, expect p (fun x => g x y) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_mul_left {X : Type} [Fintype X] (p : PMF X) (c : ℝ) (g : X → ℝ) :
    expect p (fun x => c * g x) = c * expect p g := by
  simp only [expect, Finset.mul_sum, mul_left_comm]

theorem expect_comm {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) (g : X → Y → ℝ) :
    expect p (fun x => expect q (g x)) = expect q (fun y => expect p (fun x => g x y)) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem expect_support {X : Type} [Fintype X] (p : PMF X) {g h : X → ℝ}
    (same : ∀ x ∈ p.support, g x = h x) : expect p g = expect p h := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases mem : x ∈ p.support
  · rw [same x mem]
  · have hz : p x = 0 := not_ne_iff.mp (fun ne => mem ((PMF.mem_support_iff _ _).2 ne))
    simp [hz]

private theorem expect_range {X Y : Type} [Fintype X] (p : PMF X) (read : X → Y) (g : Y → ℝ)
    (s : Finset Y) (inside : ∀ x, read x ∈ s) :
    (∑ y ∈ s, ((p.map read) y).toReal * g y) = expect p (g ∘ read) := by
  simp only [expect, PMF.map_apply, tsum_fintype, Function.comp_def]
  have fin (y : Y) (x : X) : (if y = read x then p x else 0) ≠ ⊤ := by
    split_ifs <;> simp [p.apply_ne_top x]
  simp_rw [ENNReal.toReal_sum (fun x _ => fin _ x), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (read x)]
  · simp
  · intro y _ h
    simp [h]
  · exact fun h => (h (inside x)).elim

theorem expect_map {X Y : Type} [Fintype X] [Fintype Y] (p : PMF X) (read : X → Y) (g : Y → ℝ) :
    expect (p.map read) g = expect p (g ∘ read) :=
  expect_range p read g Finset.univ (fun _ => Finset.mem_univ _)

private theorem expect_same_map {X Y Z : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) (a : X → Z) (b : Y → Z) (same : p.map a = q.map b) (g : Z → ℝ) :
    expect p (g ∘ a) = expect q (g ∘ b) := by
  let all := Finset.univ.image a ∪ Finset.univ.image b
  rw [← expect_range p a g all (fun x => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))),
    same, expect_range q b g all (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))]

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily D)
  {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)

abbrev Public := Disclosure (D n) (selectedShape K f h A)
abbrev Rest := Residual n (selectedShape K f h A)
abbrev disclosedLaw := publicLaw (f n) (selectedShape K f h A)
abbrev rest (p : Public K f h A) := residualLaw (f n) (selectedShape K f h A) p

private abbrev Word := Bits (N K f (n := n))
private abbrev MaskSeed := Bits (S K f (n := n)).seedWidth
private abbrev Sender := V19RecursiveTape.SenderTape K f (n := n)
private abbrev Draw := Word K f (n := n) × MaskSeed K f (n := n) × Public K f h A × Rest K f h A × Word K f (n := n)
private abbrev Parsed := V19FallbackLaw.Other K f (n := n)
private abbrev U := PMF.uniformOfFintype (Word K f (n := n))
private abbrev M := PMF.uniformOfFintype (MaskSeed K f (n := n))

def assembleSelected (p : Public K f h A) (x : Rest K f h A) : TwoPhaseTape :=
  assemble (sourceCode (D := D) (n := n)) (selectedShape K f h A) p x

private def draw : PMF (Draw K f h A) :=
  (U K f (n := n)).bind fun σ => (M K f (n := n)).bind fun seed =>
    (disclosedLaw K f h A).bind fun p => (rest K f h A p).bind fun x =>
      (U K f (n := n)).map fun pad₁ => (σ,seed,p,x,pad₁)

private def render (z : Draw K f h A) : Parsed K f (n := n) :=
  (z.1,z.2.1,assembleSelected K f h A z.2.2.1 z.2.2.2.1,z.2.2.2.2)

private theorem map_forget {X Y : Type} (p : PMF X) (y : Y) : p.map (fun _ => y) = PMF.pure y :=
  PMF.map_const p y

private theorem bind_to_map {X Y : Type} (p : PMF X) (g : X → Y) :
    p.bind (fun x => PMF.pure (g x)) = p.map g := rfl

private theorem split_map :
    (PMF.uniformOfFintype (Sender K f (n := n))).map (fun s => (V19FallbackLaw.split K f h A true s).1) =
      (draw K f h A).map (render K f h A) := by
  let project : Word K f (n := n) × MaskSeed K f (n := n) × TwoPhaseTape × Word K f (n := n) × Word K f (n := n) →
      Parsed K f (n := n) := fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1)
  have hmap := congrArg (fun p : PMF _ => p.map project) (selected_sender K f h A)
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, project, draw, render, assembleSelected,
    map_forget, bind_to_map, V19FallbackLaw.split, ite_true] using hmap

theorem sender_mean (score : Parsed K f (n := n) → ℝ) :
    mean (fun s => score (V19FallbackLaw.split K f h A true s).1) =
      expect (U K f (n := n)) (fun σ => expect (M K f (n := n)) (fun seed =>
        expect (disclosedLaw K f h A) (fun p => expect (U K f (n := n)) (fun pad₁ =>
          expect (rest K f h A p) (fun x => score (σ,seed,assembleSelected K f h A p x,pad₁)))))) := by
  rw [← expect_uniform]
  calc
    _ = expect (draw K f h A) (score ∘ render K f h A) :=
      expect_same_map _ _ _ _ (split_map K f h A) score
    _ = _ := by
      simp only [draw, expect_bind, expect_map, Function.comp_def, render]
      congr 1
      funext σ
      congr 1
      funext seed
      congr 1
      funext p
      exact expect_comm _ _ _

/-- The original first-checkpoint transcript and weight computed from the
disclosure, the shift, the first fallback, and the receiver's early path. -/
def publicEarly (a : Early K f (n := n) (messages := messages)) (σ pad₁ : Word K f (n := n))
    (p : Public K f h A) : Transcript × ℝ :=
  earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) (selectedShape K f h A) p) σ pad₁ a

private theorem publicEarly_nonneg (a : Early K f (n := n) (messages := messages)) (σ pad₁ : Word K f (n := n))
    (p : Public K f h A) : 0 ≤ (publicEarly K f h A Q a σ pad₁ p).2 := by
  unfold publicEarly earlyOnTree offeredOnTree
  dsimp only
  split_ifs
  · exact mul_nonneg (TwoPhaseReplay.weightedPrefix_nonneg Q _ _ _ _)
      (mul_nonneg (Q.nonneg ..) (mul_nonneg (Q.nonneg ..) (Q.nonneg ..)))
  · exact le_rfl
  · exact le_rfl

def marker (ctx w : Transcript) (i : Word K f (n := n)) (t : TwoPhaseTape) : ℝ :=
  if w.length = (V19Grid.schedule K f).secondRounds n ∧ V19MeasuredSuffix.readAt K f h A ctx w t = some i then 1 else 0

/-- The conditional residual expectation of the native completed row.
The second receiver's wire likelihood is excluded from this expectation. -/
def residualExpectation (ctx w : Transcript) (i : Word K f (n := n)) (p : Public K f h A) : ℝ :=
  ∑ x, ((rest K f h A p) x).toReal * marker K f h A ctx w i (assembleSelected K f h A p x)

private def earlyWeight (ctx : Transcript) (a : Early K f (n := n) (messages := messages))
    (z : Parsed K f (n := n)) : ℝ :=
  if (early K f h A Q a z).1 = ctx then (early K f h A Q a z).2 else 0

private theorem pool_atom (ctx w : Transcript) (i : Word K f (n := n)) (a : Early K f (n := n) (messages := messages))
    (C : ℝ) (σ pad₁ : Word K f (n := n)) (seed : MaskSeed K f (n := n))
    (p : Public K f h A) (hp : p ∈ (disclosedLaw K f h A).support)
    (residual : (publicEarly K f h A Q a σ pad₁ p).1 = ctx →
      0 < (publicEarly K f h A Q a σ pad₁ p).2 → residualExpectation K f h A ctx w i p = C) :
    expect (rest K f h A p) (fun x =>
      earlyWeight K f h A Q ctx a (σ,seed,assembleSelected K f h A p x,pad₁) *
        (wireMass Q ctx w * marker K f h A ctx w i (assembleSelected K f h A p x))) =
    expect (rest K f h A p) (fun x =>
      (wireMass Q ctx w * C) * earlyWeight K f h A Q ctx a (σ,seed,assembleSelected K f h A p x,pad₁)) := by
  let r := rest K f h A p
  let e := publicEarly K f h A Q a σ pad₁ p
  let weight := if e.1 = ctx then e.2 else 0
  let hit := fun x => marker K f h A ctx w i (assembleSelected K f h A p x)
  let likelihood := wireMass Q ctx w
  have same (x : Rest K f h A) (hx : x ∈ r.support) :
      earlyWeight K f h A Q ctx a (σ,seed,assembleSelected K f h A p x,pad₁) = weight := by
    unfold earlyWeight weight e publicEarly assembleSelected
    rw [early_assemble K f h A Q a σ pad₁ seed p x hp hx]
  calc
    _ = expect r (fun x => weight * (likelihood * hit x)) :=
      expect_support r (fun x hx => by rw [same x hx])
    _ = (likelihood * C) * weight := by
      rw [expect_mul_left, expect_mul_left]
      change weight * (likelihood * residualExpectation K f h A ctx w i p) = _
      by_cases hitCtx : e.1 = ctx
      · by_cases positive : 0 < e.2
        · rw [residual hitCtx positive, mul_comm]
        · have zero : e.2 = 0 := le_antisymm (le_of_not_gt positive) (publicEarly_nonneg K f h A Q a σ pad₁ p)
          simp [weight, zero]
      · simp [weight, hitCtx]
    _ = _ := by
      rw [← expect_const r ((likelihood * C) * weight)]
      exact expect_support r (fun x hx => by rw [same x hx])

set_option maxHeartbeats 800000 in
private theorem pool_mean (ctx w : Transcript) (i : Word K f (n := n)) (a : Early K f (n := n) (messages := messages)) (C : ℝ)
    (residual : ∀ (p : Public K f h A), p ∈ (disclosedLaw K f h A).support → ∀ σ pad₁,
      (publicEarly K f h A Q a σ pad₁ p).1 = ctx → 0 < (publicEarly K f h A Q a σ pad₁ p).2 →
      residualExpectation K f h A ctx w i p = C) :
    mean (fun s =>
      let z := (V19FallbackLaw.split K f h A true s).1
      earlyWeight K f h A Q ctx a z * (wireMass Q ctx w * marker K f h A ctx w i z.2.2.1)) =
      (wireMass Q ctx w * C) * mean (fun s => earlyWeight K f h A Q ctx a (V19FallbackLaw.split K f h A true s).1) := by
  rw [← mean_mul]
  let left := fun z : Parsed K f (n := n) => earlyWeight K f h A Q ctx a z *
    (wireMass Q ctx w * marker K f h A ctx w i z.2.2.1)
  let right := fun z : Parsed K f (n := n) => (wireMass Q ctx w * C) * earlyWeight K f h A Q ctx a z
  change mean (fun s => left (V19FallbackLaw.split K f h A true s).1) =
    mean (fun s => right (V19FallbackLaw.split K f h A true s).1)
  refine (sender_mean K f h A left).trans (Eq.trans ?_ (sender_mean K f h A right).symm)
  refine expect_support _ (fun σ _ => ?_)
  refine expect_support _ (fun seed _ => ?_)
  refine expect_support _ (fun p hp => ?_)
  refine expect_support _ (fun pad₁ _ => ?_)
  exact pool_atom K f h A Q ctx w i a C σ pad₁ seed p hp (residual p hp σ pad₁)

theorem public_group_iff (s : Sender K f (n := n)) (a : Early K f (n := n) (messages := messages))
    (t : ↥(V19CompletedRows.groups K f h A Q (V19MeasuredSuffix.publicTag K f))) :
    V19CompletedRows.groupOf K f h A Q (V19MeasuredSuffix.publicTag K f) (s,a) = t ↔
      (firstCheckpoint Q (S K f) (T K f h A) (s,a)).1 = t.val.1 := by
  rw [Subtype.ext_iff]
  change ((firstCheckpoint Q (S K f) (T K f h A) (s,a)).1,()) = t.val ↔ _
  exact ⟨congrArg Prod.fst, fun eq => Prod.ext eq (Subsingleton.elim _ _)⟩

/-- Pool the actual complete native row. Only supported disclosures with a
positive first checkpoint at this transcript enter the conditional premise. -/
theorem mass_pool (t : ↥(V19CompletedRows.groups K f h A Q (V19MeasuredSuffix.publicTag K f)))
    (w : Transcript) (i : Word K f (n := n)) (C : ℝ)
    (residual : ∀ (p : Public K f h A), p ∈ (disclosedLaw K f h A).support → ∀ σ pad₁
      (a : Early K f (n := n) (messages := messages)),
      (publicEarly K f h A Q a σ pad₁ p).1 = t.val.1 →
      0 < (publicEarly K f h A Q a σ pad₁ p).2 → residualExpectation K f h A t.val.1 w i p = C) :
    V19CompletedRows.mass K f h A Q (V19MeasuredSuffix.publicTag K f) t.val (t.val.1++w) (some i) =
      measuredWeight Q (S K f) (T K f h A) (V19CompletedRows.groupOf K f h A Q (V19MeasuredSuffix.publicTag K f)) t *
        wireMass Q t.val.1 w * C := by
  let ctx := t.val.1
  let weight := earlyWeight K f h A Q ctx
  let likelihood := wireMass Q ctx w
  let hit := marker K f h A ctx w i
  let parsed := fun s => (V19FallbackLaw.split K f h A true s).1
  have group : t.val = (ctx,()) := Prod.ext rfl (Subsingleton.elim _ _)
  have measured : measuredWeight Q (S K f) (T K f h A)
      (V19CompletedRows.groupOf K f h A Q (V19MeasuredSuffix.publicTag K f)) t =
      ∑ a : Early K f (n := n) (messages := messages), mean (fun s => weight a (parsed s)) := by
    unfold measuredWeight
    rw [mean_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply mean_congr
    intro s
    simp only [public_group_iff K f h A Q s a t, selected_early K f h A Q s a, weight, earlyWeight, ctx, parsed]
  calc
    _ = ∑ a : Early K f (n := n) (messages := messages), mean (fun s => weight a (parsed s) * (likelihood * hit (parsed s).2.2.1)) := by
      have mass := V19MeasuredSuffix.mass_eq K f h A Q ctx w i
      change V19CompletedRows.mass K f h A Q _ t.val (ctx ++ w) (some i) = _
      rw [group, mass, mean_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply mean_congr
      intro s
      simp only [weight, earlyWeight, parsed, likelihood, hit, marker]
      split_ifs <;> simp
    _ = ∑ a : Early K f (n := n) (messages := messages), (likelihood * C) * mean (fun s => weight a (parsed s)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact pool_mean K f h A Q ctx w i a C (fun p hp σ pad₁ => residual p hp σ pad₁ a)
    _ = _ := by
      rw [← Finset.mul_sum, measured]
      ring

/-- A completed or fallback row has zero mass when its physical view does
not extend the measured first checkpoint. -/
theorem mass_off_prefix (ctx view : Transcript) (want : Option (Word K f (n := n)))
    (off : ¬ ∃ w : Transcript, view = ctx ++ w) :
    V19CompletedRows.mass K f h A Q (V19MeasuredSuffix.publicTag K f) (ctx,()) view want = 0 := by
  have zero (a : Early K f (n := n) (messages := messages))
      (q : ReplyPath (↥messages) ((V19Grid.schedule K f).secondRounds n)) (z : Parsed K f (n := n)) :
      V19CompletedRows.atom K f h A Q (V19MeasuredSuffix.publicTag K f) (ctx,()) view want a q z = 0 := by
    let o := V19FallbackCheckpoint.observe K f h A Q (a.1,a.2,q) z
    have extension : ∃ w : Transcript, o.transcript = o.openingPrefix ++ w := by
      unfold o
      rw [V19MeasuredSuffix.observe_staged K f h A Q a q z]
      exact ⟨_,rfl⟩
    obtain ⟨w,eq⟩ := extension
    unfold V19CompletedRows.atom
    apply ite_eq_right
    intro yes
    have starts : o.openingPrefix = ctx := congrArg Prod.fst yes.1
    exact off ⟨w, yes.2.1.symm.trans (eq.trans (congrArg (· ++ w) starts))⟩
  simp only [V19CompletedRows.mass, zero, mean_const, Finset.sum_const_zero]

end
end OwfCommit.V19Pooling
