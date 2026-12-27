import OwfCommit.Trees.SourceProtocol
import OwfCommit.Trees.SubtreeStep
import OwfCommit.Recording.Roots.RootReplay

/-!
# Weak hiding by induction on the first-phase tree

At each level of the selected tree, relate the conditional distribution of the node to
the overlap and threshold chosen for that level.
-/
namespace OwfCommit.RecursiveHiding

open ClassicalInteraction InteractiveHashing InterleavedHiding NativeHonestTree NativeNodeHiding
open NativeSubtreeHiding ThresholdParameters ParentHiding SourceHiding
open NativeRootHiding (successes)
open scoped Classical

noncomputable section

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

def thresholdAt (level : ℕ) : Fin 7 := A.thresholds[level]?.getD 0

theorem thresholdAt_selected {level : ℕ} (valid : level < depth n) :
    thresholdAt A level = (selected A roots).2.1 ⟨level,valid⟩ := by
  have inList : level < A.thresholds.length := A.length_eq.symm ▸ valid
  unfold thresholdAt
  rw [List.getElem?_eq_getElem inList]
  rfl

/-- Private seed blocks are kept separate from the original source inputs. -/
def Tape : ℕ → Type
  | 0 => Bits n × Bits (source A roots normal false).seedWidth
  | l+1 => (Fin 7 → Tape l) × Bits (internal n l (thresholdAt A l) false).seedWidth

set_option allowUnsafeReducibility true in
attribute [local reducible] Tape

@[instance_reducible] def tapeFinite : (l : ℕ) → Fintype (Tape A roots normal l)
  | 0 => inferInstanceAs (Fintype (Bits n × Bits (source A roots normal false).seedWidth))
  | l+1 =>
    letI := tapeFinite l
    inferInstanceAs (Fintype ((Fin 7 → Tape A roots normal l) × Bits (internal n l (thresholdAt A l) false).seedWidth))

instance (l : ℕ) : Fintype (Tape A roots normal l) := tapeFinite A roots normal l

private def withSeed {T S : Type} [Fintype S] (p : T → ℝ) (x : T × S) : ℝ :=
  p x.1 / Fintype.card S

/-- Before conditioning, the source inputs and every seed block are sampled
independently. Each internal tape contains seven independent child tapes. -/
def baseLaw : (level : ℕ) → Tape A roots normal level → ℝ
  | 0 => withSeed (fun _ => 1/(2 : ℝ)^n)
  | l+1 => withSeed (fun x => ∏ i : Fin 7, baseLaw l (x i))

theorem baseLaw_nonneg (l : ℕ) (x : Tape A roots normal l) : 0 ≤ baseLaw A roots normal l x := by
  induction l with
  | zero => simp only [baseLaw, withSeed]; positivity
  | succ l ih =>
    simp only [baseLaw, withSeed]
    exact div_nonneg (Finset.prod_nonneg fun i _ => ih (x.1 i)) (Nat.cast_nonneg _)

/-- First membership follows the selected threshold at each level and
reads only source inputs. -/
def member : (level : ℕ) → Tape A roots normal level → Bool
  | 0, x => decide (SourceBucket.first f A.bucket x.1)
  | l+1, x => decide (threshold (thresholdAt A l) false ≤ successes (fun i => member l (x.1 i)))

/-- The conditional tape distribution at a successful first-membership event. -/
def conditioned (level : ℕ) : Tape A roots normal level → ℝ :=
  NativeNodeHiding.normalize (restrict (member A roots normal level) true (baseLaw A roots normal level))

private theorem seed_mass {T S : Type} [Fintype T] [Fintype S] [Nonempty S] (p : T → ℝ) :
    (∑ x : T × S, withSeed p x) = ∑ x, p x := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [withSeed, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ (p x) (by positivity)

private theorem seed_condition {T S : Type} [Fintype T] [Fintype S] [Nonempty S]
    (p : T → ℝ) (keep : T → Bool) :
    NativeNodeHiding.normalize (restrict (keep ∘ Prod.fst : T × S → Bool) true (withSeed p)) =
      withSeed (NativeNodeHiding.normalize (restrict keep true p)) := by
  have restrict_eq : restrict (keep ∘ Prod.fst : T × S → Bool) true (withSeed p) =
      withSeed (restrict keep true p) := by
    funext x
    by_cases h : keep x.1 = true <;> simp [restrict, withSeed, h]
  rw [restrict_eq]
  funext x
  unfold NativeNodeHiding.normalize
  rw [seed_mass]
  exact div_right_comm _ _ _

private theorem condition_constant {n : ℕ} (E : Bits n → Prop)
    (c : ℝ) (hc : c ≠ 0) :
    NativeNodeHiding.normalize (restrict (fun x => decide (E x)) true (fun _ => c)) = uniformOn (coverSet E) := by
  have point : restrict (fun x => decide (E x)) true (fun _ => c) = fun x => if E x then c else 0 := by
    funext x
    simp [restrict]
  rw [point]
  have sum : (∑ x, if E x then c else 0) = ((coverSet E).card : ℝ) * c := by
    rw [← Finset.sum_filter]
    simp [coverSet, nsmul_eq_mul]
  funext x
  unfold NativeNodeHiding.normalize
  rw [sum]
  by_cases yes : E x
  · have nz : ((coverSet E).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨x,(mem_coverSet x).2 yes⟩)
    simp [uniformOn, yes]
    field_simp
  · simp [uniformOn, yes]

/-- At the source, conditioning the actual uniform tape gives the selected
source-cover prior with a fresh independent source seed. -/
theorem conditioned_source : conditioned A roots normal 0 =
    SourceProtocol.seededPrior (source A roots normal false)
      (uniformOn (coverSet (SourceBucket.first f A.bucket))) := by
  simp only [conditioned, member, baseLaw]
  change NativeNodeHiding.normalize (restrict ((fun x => decide (SourceBucket.first f A.bucket x)) ∘ Prod.fst)
    true (withSeed (fun _ : Bits n => 1/(2 : ℝ)^n))) = _
  rw [seed_condition, condition_constant _ _ (by positivity)]
  rfl

/-- The same conditioned law used by a child is obtained at the previous
parent layer, with its own seed still independent after conditioning. -/
theorem conditioned_parent (level : ℕ) : conditioned A roots normal (level+1) =
    SubtreeStep.eventTape (n := n) (level := level) (thresholdAt A level) false
      (fun _ => baseLaw A roots normal level) (fun _ => member A roots normal level) := by
  simp only [conditioned, member, baseLaw]
  change NativeNodeHiding.normalize (restrict ((fun x : Fin 7 → Tape A roots normal level =>
    decide (threshold (thresholdAt A level) false ≤ successes (fun i => member A roots normal level (x i)))) ∘
      Prod.fst) true (withSeed (fun x => ∏ i : Fin 7, baseLaw A roots normal level (x i)))) = _
  rw [seed_condition]
  unfold SubtreeStep.eventTape withSeed NativeNodeHiding.normalize restrict
  simp only [decide_eq_true_eq, eventMass_eq]

theorem childPrior_eq (level : ℕ) (i : Fin 7) :
    childPrior (fun _ => baseLaw A roots normal level) (fun _ => member A roots normal level) i true =
      conditioned A roots normal level := rfl

theorem baseLaw_total (level : ℕ) : (∑ x, baseLaw A roots normal level x) = 1 := by
  induction level with
  | zero =>
    change (∑ x : Bits n × Bits (source A roots normal false).seedWidth,
      withSeed (fun _ => 1/(2:ℝ)^n) x) = 1
    rw [seed_mass]
    simp [Bits, nsmul_eq_mul]
  | succ l ih =>
    change (∑ x : (Fin 7 → Tape A roots normal l) × Bits (internal n l (thresholdAt A l) false).seedWidth,
      withSeed (fun y => ∏ i : Fin 7, baseLaw A roots normal l (y i)) x) = 1
    rw [seed_mass, ← Fintype.prod_sum]
    simp [ih]

/-- The public threshold sequence represented one parent at a time. -/
def overlapLevel : ℕ → Overlap.Level
  | 0 => Overlap.sourceLevel f A.bucket
  | l+1 => (overlapLevel l).parent (thresholdAt A l)

theorem overlapLevel_selected (level : ℕ) (valid : level ≤ depth n) :
    overlapLevel A level = selectedLevel A level := by
  induction level with
  | zero => rfl
  | succ l ih =>
    have inRange : l < depth n := valid
    rw [overlapLevel, ih inRange.le, thresholdAt_selected A 0 inRange,
      selectedLevel_succ (roots := 0) A inRange]

/-- Delete seeds and retain the source-input tuple at the chosen level. -/
def secret : (l : ℕ) → Tape A roots normal l → (overlapLevel A l).Carrier
  | 0, x => x.1
  | l+1, x => fun i => secret l (x.1 i)

theorem member_secret (level : ℕ) (x : Tape A roots normal level) :
    member A roots normal level x = (overlapLevel A level).first (secret A roots normal level x) := by
  induction level with
  | zero => simp [member, overlapLevel, secret, Overlap.sourceLevel]
  | succ l ih =>
    change decide (threshold (thresholdAt A l) false ≤ successes (fun i => member A roots normal l (x.1 i))) =
      mark ((overlapLevel A l).parent (thresholdAt A l)) false (fun i => secret A roots normal l (x.1 i))
    simp_rw [ih]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (parent_membership (overlapLevel A l) (thresholdAt A l) false (fun i => secret A roots normal l (x.1 i))).symm

private theorem push_seed {T S U : Type} [Fintype T] [Fintype S] [Nonempty S]
    (read : T → U) (p : T → ℝ) : push (read ∘ Prod.fst : T × S → U) (withSeed p) = push read p := by
  funext y
  unfold push
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have card : (Fintype.card S : ℝ) ≠ 0 := by positivity
  by_cases h : read x = y
  · simp only [Function.comp_apply, h, ite_true, withSeed, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ card
  · simp [h]

private theorem push_product {T U : Type} [Fintype T] (read : T → U) (p : T → ℝ)
    (y : Fin 7 → U) :
    push (fun x : Fin 7 → T => fun i => read (x i)) (fun x => ∏ i, p (x i)) y =
      ∏ i, push read p (y i) := by
  simp only [push]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => read (x i)) = y
  · rw [ite_eq_left h]
    simp only [congrFun h, ite_true]
  · rw [ite_eq_right h]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ne)).symm

/-- Forgetting the seed blocks leaves exactly the selected overlap law of
the source-input tuple. -/
theorem secret_marginal (level : ℕ) :
    push (secret A roots normal level) (baseLaw A roots normal level) = (overlapLevel A level).weight := by
  induction level with
  | zero =>
    change push ((id : Bits n → Bits n) ∘ Prod.fst : Bits n × Bits (source A roots normal false).seedWidth → Bits n)
      (withSeed (fun _ => 1/(2:ℝ)^n)) = _
    rw [push_seed]
    funext y
    simp [push, eq_comm, overlapLevel, Overlap.sourceLevel]
  | succ l ih =>
    change push ((fun x : Fin 7 → Tape A roots normal l => fun i => secret A roots normal l (x i)) ∘
      Prod.fst : Tape A roots normal (l+1) → _) (withSeed (fun x => ∏ i : Fin 7, baseLaw A roots normal l (x i))) = _
    rw [push_seed]
    funext y
    rw [push_product, ih]
    rfl

private theorem marked_mass {T U : Type} [Fintype T] [Fintype U] (read : T → U) (p : T → ℝ)
    (keep : U → Bool) (b : Bool) :
    (∑ y, if keep y = b then push read p y else 0) = ∑ x, if keep (read x) = b then p x else 0 := by
  unfold push
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (read x)]
  · by_cases h : keep (read x) = b <;> simp [h]
  · intro y _ h
    simp [Ne.symm h]
  · simp

theorem final_event_mass : (∑ x, if member A roots normal (depth n) x = true then
    baseLaw A roots normal (depth n) x else 0) = (RootReplay.firstCoin A : ℝ) := by
  simp_rw [member_secret]
  rw [← marked_mass, secret_marginal]
  have same : overlapLevel A (depth n) = lastLevel A := by
    rw [overlapLevel_selected A _ le_rfl]
    unfold selectedLevel lastLevel
    rw [List.take_of_length_le A.length_eq.le]
  change Overlap.childMass (overlapLevel A (depth n)).weight (overlapLevel A (depth n)).first = _
  rw [same]
  rfl

/-- The root receives independent complete native subtree tapes with the
actual selected first-membership coin. -/
def childTapes : NativeRootHiding.ChildTapes roots (Tape A roots normal (depth n)) (RootReplay.firstCoin A) where
  law := fun _ => baseLaw A roots normal (depth n)
  membership := fun _ => member A roots normal (depth n)
  nonneg := fun _ => baseLaw_nonneg A roots normal (depth n)
  coin_law _ b := by
    cases b
    · rw [NativeRootHiding.coinWeight_false, ← final_event_mass A roots normal, ← baseLaw_total A roots normal (depth n)]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by cases member A roots normal (depth n) x <;> simp
    · rw [NativeRootHiding.coinWeight_true]
      exact final_event_mass A roots normal

theorem conditional_true (i : Fin roots) :
    (childTapes A roots normal).conditional i true = conditioned A roots normal (depth n) := by
  funext x
  unfold NativeRootHiding.ChildTapes.conditional conditioned NativeNodeHiding.normalize
  simp only [childTapes, restrict, NativeRootHiding.coinWeight_true, ite_div, zero_div]
  by_cases h : member A roots normal (depth n) x = true
  · rw [ite_eq_left h, ite_eq_left h]
    have mass : (∑ z, @ite ℝ (member A roots normal (depth n) z = true) (Classical.propDecidable _)
        (baseLaw A roots normal (depth n) z) 0) = (RootReplay.firstCoin A : ℝ) := by
      refine Eq.trans ?_ (final_event_mass A roots normal)
      exact Finset.sum_congr rfl fun z _ => by cases member A roots normal (depth n) z <;> simp
    exact congrArg (fun den => baseLaw A roots normal (depth n) x / den) mass.symm
  · rw [ite_eq_right h, ite_eq_right h]

variable {bound : ℕ}

/-- Per-node public schedule data for a finite selected first-phase tree.
Every leaf is the selected native source. Every internal protocol is built
by plugging the specified child schedule into the native parent. -/
inductive Plan : (level : ℕ) → Protocol (Tape A roots normal level) (Bits (output n level)) (WireWord bound) → Type
  | source : Plan 0 (SourceProtocol.protocol A roots normal false bound)
  | parent {level : ℕ} (valid : level < depth n)
      {s : Fin 7 → Protocol (Tape A roots normal level) (Bits (output n level)) (WireWord bound)}
      (subtrees : ∀ i, Plan level (s i)) (visits : Scheduled s) :
      Plan (level+1) (SubtreeStep.compose (internal n level (thresholdAt A level) false)
        NativeTargetHash.pack visits)

/-- Weak hiding of the first-phase output at every height of a selected
tree, under arbitrary supplied public child schedules. No collision bound
at an internal node is a hypothesis. -/
theorem first_attains (room : 1 ≤ bound) {level : ℕ}
    {P : Protocol (Tape A roots normal level) (Bits (output n level)) (WireWord bound)}
    (tree : Plan A roots normal level P) (g : ℝ) (h : P.Attains (conditioned A roots normal level) g) :
    g ≤ weakRate (output n level) := by
  induction tree generalizing g with
  | source =>
    rw [conditioned_source] at h
    exact SourceProtocol.first_attains A roots normal room h
  | @parent level valid s subtrees visits ih =>
    rw [conditioned_parent] at h
    apply SubtreeStep.attains_parent (thresholdAt A level) false room visits _
      (fun _ => baseLaw_nonneg A roots normal level) _ _ g h
    intro i score attain
    rw [childPrior_eq] at attain
    exact ih i score attain

/-- At the full selected depth, the subtree root has the claimed width and
the first-phase weak collision rate used by the final extraction. -/
theorem first_final_attains (room : 1 ≤ bound)
    {P : Protocol (Tape A roots normal (depth n)) (Bits (output n (depth n))) (WireWord bound)}
    (tree : Plan A roots normal (depth n) P) (g : ℝ)
    (h : P.Attains (conditioned A roots normal (depth n)) g) : g ≤ weakRate (k n) := by
  simpa [output] using first_attains A roots normal room tree g h

private def castOutput {X M : Type} {a b : ℕ} (width : a = b)
    (P : Protocol X (Bits a) M) : Protocol X (Bits b) M := width ▸ P

private theorem castOutput_attains {X M : Type} [Fintype X] [Fintype M] [Nonempty M] {a b : ℕ}
    (width : a = b) (P : Protocol X (Bits a) M) (p : X → ℝ) (g : ℝ) :
    (castOutput width P).Attains p g ↔ P.Attains p g := by
  subst b
  rfl

/-- A root child is a completed selected-depth plan whose private output
has been transported to the final `k n` width. -/
structure FinalPlan (bound : ℕ) where
  protocol : Protocol (Tape A roots normal (depth n)) (Bits (output n (depth n))) (WireWord bound)
  plan : Plan A roots normal (depth n) protocol

def FinalPlan.child (P : FinalPlan A roots normal bound) :
    Protocol (Tape A roots normal (depth n)) (Bits (k n)) (WireWord bound) :=
  castOutput (final_output n) P.protocol

/-- Public schedule data for the complete family of first-phase root children. -/
structure RootSchedule where
  bound : ℕ
  room : 1 ≤ bound
  children : Fin roots → FinalPlan A roots normal bound
  visits : Scheduled (fun i => (children i).child A roots normal)

variable {A roots normal}

/-- Compile the supplied first-phase root-child order against the actual
reply policy. The selected-child bound is derived from its finite plan. -/
def RootSchedule.localRun (P : RootSchedule A roots normal) {messages : Finset Message} (Q : ReplyPolicy messages) :
    RootReplay.LocalRun roots (k n) (RootReplay.firstCoin A) :=
  let table := ReplyTable.ofPolicy Q WireWord.wire
  let C := P.visits.compile table []
  { X := Tape A roots normal (depth n)
    M := WireWord P.bound
    tapes := childTapes A roots normal
    child := fun i => (P.children i).child A roots normal
    run := C.run
    legal := P.visits.compile_valid table []
    trace := C.view
    selected := fun i g h => by
      rw [conditional_true A roots normal i] at h
      apply first_final_attains A roots normal P.room (P.children i).plan g
      exact (castOutput_attains (final_output n) (P.children i).protocol _ _).mp h }

end
end OwfCommit.RecursiveHiding
