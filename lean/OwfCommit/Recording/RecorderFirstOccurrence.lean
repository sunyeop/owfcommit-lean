import OwfCommit.Recording.RecorderMarginals

/-!
# First occurrences in the stopped recorder

The mass of fresh trials returning a missing candidate equals the mass of first occurrences
at a uniform position in the complete virtual history. Averaging over checkpoints and adding
terminal witnesses preserve this equality.
-/
namespace OwfCommit.RecorderFirstOccurrence

open ClassicalInteraction RecorderInstrument RecorderMarginals RecordingCoverage
open scoped Classical ComplexOrder
noncomputable section

variable {E A : Type}

/-- Membership in the saved list is witnessed by an earlier successful slot.
Repeated candidates stay in the list and give the same membership predicate. -/
theorem mem_candidates_iff (k : ℕ) (h : History E A k) (a : A) :
    a ∈ History.candidates k h ↔ ∃ i : Fin k, (History.record k h i).2 = some a := by
  induction k with
  | zero =>
    exact ⟨fun h => (List.not_mem_nil h).elim, fun ⟨i,_⟩ => i.elim0⟩
  | succ k ih =>
    obtain ⟨⟨e,b⟩,h⟩ := h
    have slots : (∃ i : Fin (k+1), (History.record (k+1) ((e,b),h) i).2 = some a) ↔
        b = some a ∨ ∃ i : Fin k, (History.record k h i).2 = some a := by
      refine ⟨?_, ?_⟩
      · rintro ⟨i,hi⟩
        exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi
      · rintro (he | ⟨i,hi⟩)
        · exact ⟨0,he⟩
        · exact ⟨i.succ,hi⟩
    rw [slots]
    cases b with
    | none => simpa [History.candidates] using ih h
    | some b => simp only [History.candidates, List.mem_cons, Option.some.injEq, ih h, eq_comm]

theorem atPrefixRecord_here (W : ℕ) (j : Fin W) (h : History E A W) :
    (atPrefixRecord W j h).2 = History.record W h j := by
  induction W with
  | zero => exact j.elim0
  | succ W ih =>
    obtain ⟨first,rest⟩ := h
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · exact ih k rest

theorem atPrefixRecord_earlier (W : ℕ) (j : Fin W) (h : History E A W) (i : Fin j.val) :
    History.record j.val (atPrefixRecord W j h).1 i =
      History.record W h (i.castLT (i.isLt.trans j.isLt)) := by
  induction W with
  | zero => exact j.elim0
  | succ W ih =>
    obtain ⟨first,rest⟩ := h
    revert i
    refine Fin.cases (fun i => i.elim0) (fun k => ?_) j
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · rfl
    · have index :
          (l.succ.castLT (l.succ.isLt.trans k.succ.isLt) : Fin (W+1)) =
            (l.castLT (l.isLt.trans k.isLt)).succ := by
        apply Fin.ext
        rfl
      change History.record k.val (atPrefixRecord W k rest).1 l =
        History.record (W+1) (first,rest) (l.succ.castLT (l.succ.isLt.trans k.succ.isLt))
      rw [index]
      exact ih k rest l

/-- The fresh terminal trial accepts a string absent from the actual list
returned at the stop, including when the list is empty. -/
def missing (k : ℕ) (z : History E A k × E × Option A) : Prop :=
  ∃ a, z.2.2 = some a ∧ a ∉ History.candidates k z.1

def historyTrial (W : ℕ) (h : History E A W) (j : Fin W) : Option A :=
  (History.record W h j).2

theorem missing_iff_fresh (W : ℕ) (j : Fin W) (h : History E A W) :
    missing j.val (atPrefixRecord W j h) ↔ Fresh (historyTrial W h) j := by
  have inList (a : A) :
      a ∈ History.candidates j.val (atPrefixRecord W j h).1 ↔
        ∃ i : Fin W, i < j ∧ historyTrial W h i = some a := by
    rw [mem_candidates_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i,hi⟩
      refine ⟨i.castLT (i.isLt.trans j.isLt), i.isLt, ?_⟩
      rw [historyTrial, ← atPrefixRecord_earlier W j h i]
      exact hi
    · rintro ⟨i, hi, ha⟩
      refine ⟨i.castLT hi, ?_⟩
      rw [atPrefixRecord_earlier]
      exact ha
  have here := congrArg Prod.snd (atPrefixRecord_here W j h)
  change (atPrefixRecord W j h).2.2 = historyTrial W h j at here
  cases value : historyTrial W h j with
  | none => simp [missing, Fresh, here, value]
  | some a =>
    simp [missing, here, value, inList, not_and, Fresh]

section Recorder

variable {Ω : Type} [Fintype Ω] [Fintype E] [Fintype A] {d r : ℕ}

theorem eventMass_scoreMass {Y : Type} [Fintype Y] (I : Instrument Y d)
    (ρ : JointOperator d r) (event : Y → Prop) :
    eventMass I ρ event = scoreMass I ρ (fun z => if event z then 1 else 0) := by
  unfold eventMass scoreMass
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : event z <;> simp [h]

/-- Exact missing mass of the actual live recorder followed by one fresh
trial. The stop index has already been sampled by the recorder. -/
def liveMissing (P : Plan Ω E A d) (W : ℕ) [NeZero W] (ρ : JointOperator d r) : ℝ :=
  eventMass (P.liveProbe W) ρ (fun z => missing z.2.1.val z.2.2)

theorem liveMissing_after_stop (P : Plan Ω E A d) (W : ℕ) [NeZero W]
    (ρ : JointOperator d r) :
    liveMissing P W ρ =
      ∑ ω : Ω, ∑ j : Fin W, ∑ h : History E A j.val, ∑ e : E, ∑ a : Option A,
        if missing j.val (h,e,a) then
          ((P.trial ω).branch a ((P.liveStopped W).branch ⟨ω,j,h,e⟩ ρ)).trace.re
        else 0 := by
  simp only [liveMissing, eventMass, Fintype.sum_sigma, Fintype.sum_prod_type,
    P.liveProbe_after_stop]

private theorem missing_slot_eq (P : Plan Ω E A d) (ω : Ω) (W : ℕ) (j : Fin W)
    (ρ : JointOperator d r) :
    eventMass (P.lookaheadAt ω j.val) ρ (missing j.val) =
      eventMass (P.runCycles ω W) ρ (fun h => Fresh (historyTrial W h) j) := by
  rw [eventMass_scoreMass, eventMass_scoreMass, ← joint_prefix_score P ω W j]
  simp only [missing_iff_fresh]

theorem liveMissing_eq_virtual (P : Plan Ω E A d) (W : ℕ) [NeZero W]
    (ρ : JointOperator d r) :
    liveMissing P W ρ =
      uniformStopMass (fun z : Σ _ : Ω, History E A W => ((P.virtual W).branch z ρ).trace.re)
        (fun z j => Fresh (historyTrial W z.2) j) := by
  have slots :
      liveMissing P W ρ =
        (∑ j : Fin W, ∑ ω : Ω, eventMass (P.lookaheadAt ω j.val) (P.root.branch ω ρ)
          (missing j.val)) / (W : ℝ) := by
    unfold liveMissing eventMass
    simp only [Fintype.sum_sigma, Finset.sum_div]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (Fin W)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ =>
      Finset.sum_congr rfl fun z _ => ?_
    rcases z with ⟨h,e,a⟩
    rw [P.liveProbe_branch_eq_lookahead, P.lookahead_branch]
    simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    by_cases he : missing j.val (h,e,a) <;> simp [he, div_eq_mul_inv, mul_comm]
  rw [slots]
  simp_rw [missing_slot_eq P _ W]
  simp only [eventMass, uniformStopMass, Fintype.sum_sigma, P.virtual_branch]

variable {C : Type} [Fintype C] {T : ℕ}

/-- Average the live missing event on the original source checkpoint blocks.
The checkpoint matrices already contain their path weights. -/
def missingMass (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (W : ℕ) [NeZero W] : ℝ :=
  (∑ t : Fin T, ∑ c, liveMissing (P c) W (Q.block t c)) / (T : ℝ)

theorem missingMass_eq_virtual (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (W : ℕ) [NeZero W] :
    missingMass Q P W = uniformStopMass (liveWeight Q (fun c => (P c).virtual W))
      (fun z j => Fresh (historyTrial W z.2.2.2) j) := by
  let m (j : Fin W) (t : Fin T) (c : C) :=
    eventMass ((P c).virtual W) (Q.block t c) (fun z => Fresh (historyTrial W z.2) j)
  calc
    _ = (∑ t, ∑ c, (∑ j, m j t c) / (W : ℝ)) / (T : ℝ) := by
      simp only [missingMass, liveMissing_eq_virtual, m, uniformStopMass, eventMass]
    _ = ((∑ j, ∑ t, ∑ c, m j t c) / (T : ℝ)) / (W : ℝ) := by
      simp only [← Finset.sum_div]
      rw [div_div, div_div, mul_comm (W : ℝ)]
      congr 1
      calc
        (∑ t, ∑ c, ∑ j, m j t c) = ∑ t, ∑ j, ∑ c, m j t c := by
          exact Finset.sum_congr rfl (fun t _ => Finset.sum_comm (f := fun c j => m j t c))
        _ = _ := Finset.sum_comm
    _ = _ := by
      unfold uniformStopMass
      apply congrArg (fun x : ℝ => x / (W : ℝ))
      simp only [Finset.sum_div, Fintype.sum_prod_type, m, eventMass]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => ?_
      by_cases h : Fresh (historyTrial W z.2) j <;> simp [h, liveWeight]

/-- Extending the virtual history by post-trajectory witnesses leaves the
actual coarse missing-candidate event unchanged. -/
theorem missingMass_eq_decorated {X : Type} [Fintype X]
    (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (W : ℕ) [NeZero W]
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A) :
    missingMass Q P W =
      uniformStopMass (decoratedWeight (W := W) Q P fine forget) (fun z => Fresh (rootTrial z)) := by
  rw [missingMass_eq_virtual]
  unfold uniformStopMass
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  change (if Fresh (historyTrial W z.2.2.2) j then _ else 0) =
    ∑ a : Fin W → Option X, if Fresh (historyTrial W z.2.2.2) j then
      decoratedWeight Q P fine forget (z,a) else 0
  by_cases isFresh : Fresh (historyTrial W z.2.2.2) j
  · simpa only [isFresh, ite_true] using (decorated_coarse Q P fine forget z).symm
  · simp [isFresh]

/-- Any positive complete coarse branch has a positive corresponding
terminal branch at each of its prefixes. -/
theorem prefix_branch_positive (P : Plan Ω E A d) (ω : Ω) (W : ℕ) (j : Fin W)
    (h : History E A W) (ρ : JointOperator d r) (hρ : ρ.PosSemidef)
    (positive : 0 < ((P.runCycles ω W).branch h ρ).trace.re) :
    0 < ((P.lookaheadAt ω j.val).branch (atPrefixRecord W j h) ρ).trace.re := by
  let target := atPrefixRecord W j h
  let select (z : History E A j.val × E × Option A) : ℝ := if z = target then 1 else 0
  have bound :
      ((P.runCycles ω W).branch h ρ).trace.re ≤
        scoreMass (P.runCycles ω W) ρ (fun h' => select (atPrefixRecord W j h')) := by
    unfold scoreMass
    have nonneg (h' : History E A W) :
        0 ≤ ((P.runCycles ω W).branch h' ρ).trace.re * select (atPrefixRecord W j h') := by
      apply mul_nonneg (Complex.nonneg_iff.mp ((P.runCycles ω W).branch_pos h' hρ).trace_nonneg).1
      unfold select
      split <;> norm_num
    simpa [select, target] using
      Finset.single_le_sum (fun h' _ => nonneg h') (Finset.mem_univ h)
  rw [joint_prefix_score, scoreMass, Finset.sum_eq_single target] at bound
  · simpa [select, target] using positive.trans_le bound
  · intro z _ hne
    simp [select, hne]
  · simp

/-- Positivity of the decorated weight certifies a matching witness on the
actual fine terminal branch. The fallback for zero-mass fibers is excluded. -/
theorem decorated_terminal_support {X : Type} [Fintype X]
    (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (W : ℕ) [NeZero W]
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (refines : ∀ c, RefinesTrial (r := r) (P c) (fine c) forget)
    (z : DecoratedRootPath C Ω E A X T W) (j : Fin W)
    (positive : 0 < decoratedWeight Q P fine forget z) :
    let t := z.1.1
    let c := z.1.2.1
    let ω := z.1.2.2.1
    let pre := atPrefixRecord W j z.1.2.2.2
    forget (z.2 j) = rootTrial z j ∧
      0 < (((P c).lookaheadFine W (fine c)).branch
        ⟨ω,j,pre.1,pre.2.1,z.2 j⟩ (Q.block t c)).trace.re := by
  rcases z with ⟨⟨t,c,ω,h⟩, witnesses⟩
  let path : RootPath C Ω E A T W := (t,c,⟨ω,h⟩)
  let q (i : Fin W) := fineConditional Q P fine forget path i (witnesses i)
  have hn (i : Fin W) : 0 ≤ q i := fineConditional_nonneg Q P fine forget path i (witnesses i)
  let base := liveWeight Q (fun c => (P c).virtual W) path
  change 0 < base * ∏ i, q i at positive
  have basePos : 0 < base := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (Finset.prod_nonneg fun i _ => hn i))) positive
  have qPos : 0 < q j := by
    by_contra! h
    have zero : (∏ i, q i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (le_antisymm h (hn j))
    rw [zero, mul_zero] at positive
    exact (lt_irrefl 0) positive
  let ρ := (P c).root.branch ω (Q.block t c)
  have hρ : ρ.PosSemidef := (P c).root.branch_pos ω (Q.block_pos t c)
  have pathPos : 0 < (((P c).runCycles ω W).branch h ρ).trace.re := by
    have hs : 0 < (((P c).virtual W).branch ⟨ω,h⟩ (Q.block t c)).trace.re / (T : ℝ) := basePos
    rw [(P c).virtual_branch] at hs
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg T))) hs
  let pre := atPrefixRecord W j h
  let fiber := fineFiber (P c) (fine c) forget ω j.val ρ pre
  have hpre := prefix_branch_positive (P c) ω W j h ρ hρ pathPos
  have sumPos : 0 < ∑ x, fiber x := by
    exact lt_of_lt_of_eq hpre (fineFiber_sum (P c) (fine c) forget (refines c) ω j.val ρ pre).symm
  have fiberPos : 0 < fiber (witnesses j) := by
    have cancel : (∑ x, fiber x) * q j = fiber (witnesses j) :=
      sum_mul_normalizeMass (q := fiber) (fineFiber_nonneg (P c) (fine c) forget ω j.val hρ pre) none _
    rw [← cancel]
    exact mul_pos sumPos qPos
  have matchLabel : forget (witnesses j) = pre.2.2 := by
    by_contra h
    have zero : fiber (witnesses j) = 0 := by simp [fiber, fineFiber, h]
    rw [zero] at fiberPos
    exact (lt_irrefl 0) fiberPos
  dsimp only
  change forget (witnesses j) = historyTrial W h j ∧ _
  refine ⟨matchLabel.trans (congrArg Prod.snd (atPrefixRecord_here W j h)), ?_⟩
  rw [(P c).lookaheadFine_branch, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have positiveSlots : 0 < (W : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  apply mul_pos (inv_pos.mpr positiveSlots)
  simpa only [fiber, fineFiber, matchLabel, ite_true] using fiberPos

end Recorder
end
end OwfCommit.RecorderFirstOccurrence
