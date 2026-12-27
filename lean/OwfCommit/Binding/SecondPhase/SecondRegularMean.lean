import OwfCommit.Binding.SecondPhase.SecondTreeSlices
import OwfCommit.Recording.Roots.RegularCandidateMean

/-! Expected second-phase candidate counts on the actual regular subtree. -/
namespace OwfCommit.SecondRegularMean

open NativeHonestTree NativeTape.Reader NativeTreeProtocol NativeSenderOpening HonestOpening TwoPhaseCommitment
open PrivateStopping ParentCountingLaw SubtreeTupleLaw CausalIH ReachedParentCount
open SecondTreeSlices SecondTreeCover SecondThresholdEvent
open scoped Classical ENNReal

open private OwfCommit.SubtreeTupleLaw.expect_mono_support from OwfCommit.Trees.SubtreeTupleLaw
open private OwfCommit.ReachedParentCount.expect_congr from OwfCommit.Recording.Roots.ReachedParentCount
open private OwfCommit.ParentBudget.affine_expect from OwfCommit.Binding.SecondPhase.ParentBudget
open private OwfCommit.RegularCandidateMean.regular_path_nonempty from OwfCommit.Recording.Roots.RegularCandidateMean

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) {C : Circuit} (D : Recording C)

private abbrev R := ExchangeGrammar.rule K f
private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev slack := TreeSourceExtraction.heavySlack n
private abbrev outside := TreeCandidates.allowed K f n normal i
private abbrev light := lightAt K f n normal i (slack n)

/-- A surviving entry is on the selected second branch at the actual clock. -/
def Entry (prior : Jobs) (p : Option (Row D)) : Prop := ∀ x, p = some x →
  x.transcript.length = clockAt K f n i prior ∧
    (x.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true]

theorem reached {prior block : Jobs} {p : Option (Row D)} {x : Row D}
    (entry : Entry K f n i D prior p)
    (seen : some x ∈ (freshJobs D (R K f) n block (clockAt K f n i prior) p).support) :
    x.transcript.length = clockAt K f n i (prior++block) ∧
      (x.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true] := by
  obtain ⟨q,tail,same,history,_,len⟩ := freshJobs_extension D (R K f) n block _ seen
  obtain ⟨atClock,branch⟩ := entry q same
  have early : SecondJobGuard.branchIndex K f n i < q.transcript.length := by
    rw [atClock]
    simp only [clockAt,SecondJobGuard.branchIndex,SecondJobGuard.start]
    omega
  constructor
  · rw [history,List.length_append,atClock,len,clockAt_append]
  · rw [history,List.getElem?_append_left early,branch]

section Parent

variable {m : ℕ} (children : Fin m → Shape) (path : List ℕ) (opened : Fin m → FirstTree)

abbrev kept : Finset (Fin m) := keepChildren (outside K f n normal i) (light K f n normal i) children path opened
abbrev observed (a : Fin m) (p : Row D) : Finset Message :=
  wordsAt K f n normal i (slack n) (children a) (path ++ [a.val]) (opened a) p.transcript
abbrev childWidths := fun a : Fin m => (secondSpec (children a)).outputWidth

/-- Only the kept bad children need an upper bound, at each actual
post-sibling entry row. -/
def ChildMeans (prior : Jobs) (p : Option (Row D)) : Prop :=
  ∀ a ∈ kept K f n normal i children path opened, ∀ x,
    some x ∈ (freshJobs D (R K f) n (beforeChild (childJobs children) a) (clockAt K f n i prior) p).support →
    expect (freshJobs D (R K f) n (childJobs children a)
      (clockAt K f n i prior + clock (beforeChild (childJobs children) a)) (some x))
      (fun o => o.elim 0 fun y => ((observed K f n normal i D children path opened a y).card : ℝ≥0∞)) ≤ 32

def tupleBound : ℝ≥0∞ := ∏ a : Fin m,
  if a ∈ kept K f n normal i children path opened then (32 : ℝ≥0∞) else (2 : ℝ≥0∞)^(childWidths children a)

/-- The expected number of tuples for the fixed first opening, immediately
before the native parent receives its first row. -/
theorem tuple_mean_le {id : ℕ} (P Q : NodeSpec) (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) = prior ++ secondOrder (.parent id P Q m children) ++ later)
    (p : Option (Row D)) (entry : Entry K f n i D prior p)
    (localMean : ChildMeans K f n normal i D children path opened prior p) :
    expect (freshJobs D (R K f) n (childBlock children) (clockAt K f n i prior) p)
      (fun o => o.elim 0 fun x => ((SecondTupleCount.fixedTuples (childWidths children)
        (kept K f n normal i children path opened)
        (fun a => observed K f n normal i D children path opened a x)).card : ℝ≥0∞)) ≤
      tupleBound K f n normal i children path opened := by
  exact SecondTupleCount.mean_le _ _ D (R K f) n (childJobs children) _ (fun _ => 32) _ p localMean
    (fun a _ mid last seen finish => child_retains K f n normal i (slack n) D P Q children path opened
      prior later part p (fun q same => (entry q same).1) a seen finish)

/-- Carry the conditional child means through the actual parent job at
any height. Failed executions contribute zero on the original PMF. -/
theorem parent_mean_le {id : ℕ} (P Q : NodeSpec) (record : NodeRecord) (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) = prior ++ secondOrder (.parent id P Q m children) ++ later)
    (p : Option (Row D)) (entry : Entry K f n i D prior p)
    (localMean : ChildMeans K f n normal i D children path opened prior p) :
    expect (freshJobs D (R K f) n (secondOrder (.parent id P Q m children)) (clockAt K f n i prior) p)
      (fun o => o.elim 0 fun x => ((wordsAt K f n normal i (slack n)
        (.parent id P Q m children) path (.parent record m opened) x.transcript).card : ℝ≥0∞)) ≤
      24 + ((2 : ℝ≥0∞)^(Q.outputWidth+1) / 2^Q.hashWidth) * tupleBound K f n normal i children path opened := by
  let block := childBlock children
  let cut := clockAt K f n i (prior++block)
  let μ := freshJobs D (R K f) n block (clockAt K f n i prior) p
  let scoreSet (o : Option (Row D)) := o.elim ∅ fun x => wordsAt K f n normal i (slack n)
    (.parent id P Q m children) path (.parent record m opened) x.transcript
  let score (o : Option (Row D)) : ℝ≥0∞ := (scoreSet o).card
  let tuples (o : Option (Row D)) : ℝ≥0∞ := o.elim 0 fun x =>
    (SecondTupleCount.fixedTuples (childWidths children) (kept K f n normal i children path opened)
      (fun a => observed K f n normal i D children path opened a x)).card
  let slope : ℝ≥0∞ := (2 : ℝ≥0∞)^(Q.outputWidth+1) / 2^Q.hashWidth
  have each (o) (seen : o ∈ μ.support) :
      expect (freshJobs D (R K f) n [(id,Q)] cut o) score ≤ 24 + slope * tuples o := by
    rcases o with _ | x
    · rw [freshJobs_none,expect_pure]
      simp [score,scoreSet]
    obtain ⟨time,branch⟩ := reached K f n i D entry seen
    simp only [freshJobs,PMF.bind_pure]
    change expect (freshRows D (R K f) n Q.challenges Q.outputWidth 0 cut (some x))
      (fun o => ((scoreSet o).card : ℝ≥0∞)) ≤ _
    rw [← expect_map (freshRows D (R K f) n Q.challenges Q.outputWidth 0 cut (some x))
      scoreSet (fun s => (s.card : ℝ≥0∞))]
    have law := parent_jobWords K f n normal i (slack n) D P Q children path record opened prior later part x time.ge
    change (freshRows D (R K f) n Q.challenges Q.outputWidth 0 cut (some x)).map scoreSet = _ at law
    rw [law]
    have split := split_parent children prior later part
    refine (SecondParentCount.job_bounds K f n normal i D (prior++block) later id Q _ _ _ split x branch time).1.trans ?_
    unfold slope tuples SecondParentCount.tupleDensity
    rw [Option.elim_some, ← mul_div_assoc,mul_div_right_comm]
    rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp
  have score_agrees : (fun o : Option (Row D) => o.elim 0 (fun x =>
      ((wordsAt K f n normal i (slack n) (.parent id P Q m children) path (.parent record m opened) x.transcript).card : ℝ≥0∞))) = score := by
    funext o
    cases o <;> simp [score,scoreSet]
  rw [score_agrees]
  change expect (freshJobs D (R K f) n (block ++ [(id,Q)]) _ p) score ≤ _
  rw [freshJobs_append,expect_bind,← clockAt_append K f n i prior block]
  refine (OwfCommit.SubtreeTupleLaw.expect_mono_support μ each).trans ?_
  rw [OwfCommit.ParentBudget.affine_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (tuple_mean_le K f n normal i D children path opened P Q prior later part p entry localMean) zero_le)

end Parent

private theorem fixed_product (keep : Finset (Fin 7)) (k : ℕ) :
    (∏ a : Fin 7, if a ∈ keep then (32 : ℝ≥0∞) else (2 : ℝ≥0∞)^k) =
      (32 : ℝ≥0∞)^keep.card * (2 : ℝ≥0∞)^((7-keep.card)*k) := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
    Finset.prod_const, ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ keep)]
  simp only [Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm k (7-keep.card)]

private theorem fixed_ceiling {k v : ℕ} (width : 37 ≤ k) (good : v ≤ 6)
    (keep : Finset (Fin 7)) (kept : keep.card = v+1) :
    24 + ((2 : ℝ≥0∞)^(k-37+1) / 2^((7-v)*(k-1)-3)) *
      (∏ a : Fin 7, if a ∈ keep then (32 : ℝ≥0∞) else (2 : ℝ≥0∞)^k) ≤ 32 := by
  let w := 6-v
  have free : w ≤ 6 := Nat.sub_le ..
  have one : w+1 = 7-v := by dsimp [w]; omega
  have keptWidth : 7-w = v+1 := by dsimp [w]; omega
  have freeWidth : 7-(v+1) = w := by dsimp [w]; omega
  have multiplicity : (1 : ℝ≥0∞) ≤ (Nat.choose 7 w : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (show w ≤ 7 by omega))
  rw [fixed_product,kept,freeWidth,← keptWidth,← one]
  apply le_trans _ (ParentBudget.internal_ceiling width free)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right multiplicity zero_le)

private abbrev regular := RegularCandidateMean.regular K f n normal i
private abbrev widths := RegularCandidateMean.widths K f n normal i
private abbrev fit := (ProtocolGrid.normal_iff K f n).mp normal
private abbrev grid := ProtocolGrid.thresholdAt K f n (fit K f n normal) ((ProtocolGrid.schedule K f).copies.pair n i).1

private theorem second_parameters (l id : ℕ) (path : List ℕ)
    (site : AtPath (regular K f n normal i (l+1) id) (SourceCompletion.shape K f n normal i) path) :
    let v := outside K f n normal i path
    let k := ThresholdParameters.output n l
    let N := (widths K f n normal i (l+1)).2
    v ≤ 6 ∧ 37 ≤ k ∧ N.outputWidth = k-37 ∧ N.hashWidth = (7-v)*(k-1)-3 := by
  dsimp only
  have nonempty := OwfCommit.RegularCandidateMean.regular_path_nonempty K f n normal i (l+1) id path site
  have plen : 0 < path.length := List.length_pos_iff.mpr nonempty
  have levels := RegularCandidateMean.path_level K f n normal i (l+1) id path site
  have below : l < ThresholdParameters.depth n := by omega
  have diff : ThresholdParameters.depth n - path.length = l := by omega
  have hasChild : path.isEmpty = false := by cases path <;> simp_all
  have allow : outside K f n normal i path = ((grid K f n normal i).2.1 ⟨l,below⟩).val := by
    simp [TreeCandidates.allowed,hasChild,diff,below,grid]
  rw [allow]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have := ThresholdParameters.k_min n
    unfold ThresholdParameters.output
    omega
  · change ThresholdParameters.output n (l+1) = ThresholdParameters.output n l - 37
    unfold ThresholdParameters.output
    omega
  · change ThresholdParameters.branchWidth
      (if h : l < ThresholdParameters.depth n then (grid K f n normal i).2.1 ⟨l,h⟩ else 0)
      (ThresholdParameters.output n l) true = _
    rw [dite_eq_left below]
    rfl

theorem second_internal_ceiling (l id : ℕ) (path : List ℕ)
    (site : AtPath (regular K f n normal i (l+1) id) (SourceCompletion.shape K f n normal i) path)
    (keep : Finset (Fin 7)) (kept : keep.card = outside K f n normal i path+1) :
    let k := ThresholdParameters.output n l
    let N := (widths K f n normal i (l+1)).2
    24 + ((2 : ℝ≥0∞)^(N.outputWidth+1) / 2^N.hashWidth) *
      (∏ a : Fin 7, if a ∈ keep then (32 : ℝ≥0∞) else (2 : ℝ≥0∞)^k) ≤ 32 := by
  dsimp only
  obtain ⟨good,width,out,hash⟩ := second_parameters K f n normal i l id path site
  rw [out,hash]
  exact fixed_ceiling width good keep kept

private abbrev bucket := SecondSourceCount.bucket K f n normal i
private abbrev leafSpec := SecondSourceCount.spec (d := d n) (bucket K f n normal i) (fit K f n normal)

private theorem light_value {y : Message} (small : light K f n normal i y) :
    ∃ value : Bits (d n), ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value = y ∧
      SecondSourceCount.light (f n) (bucket K f n normal i) value := by
  obtain ⟨value,padded,small⟩ := small
  refine ⟨value,padded,(SecondSourceCount.light_iff_real _ _ _).mpr ?_⟩
  have fiber : (Finset.univ.filter fun x => f n x = value) = NativeNodeHiding.sourceFiber (f n) value := by
    ext x
    simp [NativeNodeHiding.sourceFiber,NativeNodeHiding.coverSet]
  rw [← fiber]
  exact small

private theorem source_mean_le (id : ℕ) (P : NodeSpec) (path : List ℕ) (record : NodeRecord) (y : Message)
    (small : light K f n normal i y) (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) = prior ++ (id,leafSpec K f n normal i)::later)
    (p : Option (Row D)) (entry : Entry K f n i D prior p) :
    expect (freshJobs D (R K f) n [(id,leafSpec K f n normal i)] (clockAt K f n i prior) p)
      (fun o => o.elim 0 fun x => ((wordsAt K f n normal i (slack n)
        (.source id P (leafSpec K f n normal i)) path (.leaf record y) x.transcript).card : ℝ≥0∞)) ≤ 32 := by
  rcases p with _ | p
  · rw [freshJobs_none, expect_pure]
    exact (zero_le : (0 : ℝ≥0∞) ≤ 32)
  obtain ⟨value,padded,valueLight⟩ := light_value K f n normal i small
  rw [← padded]
  let N := leafSpec K f n normal i
  let j := clockAt K f n i prior
  let μ := freshJobs D (R K f) n [(id,N)] j (some p)
  let score (o : Option (Row D)) : ℝ≥0∞ := o.elim 0 fun x =>
    (SecondSourceCount.words (f n) (bucket K f n normal i) (fit K f n normal) value (x.transcript.drop j)).card
  have agrees (o) (seen : o ∈ μ.support) :
      (o.elim 0 fun x => ((wordsAt K f n normal i (slack n) (.source id P N) path
        (.leaf record (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value)) x.transcript).card : ℝ≥0∞)) = score o := by
    rcases o with _ | x
    · rfl
    have endTime := (reached K f n i D entry seen).1
    have len : (x.transcript.drop j).length = N.rounds := by
      rw [List.length_drop,endTime,clockAt_append]
      simp [j,clock]
    have localWords := source_at_job K f n normal i (slack n) id P path record value prior later part x.transcript
    change wordsAt K f n normal i (slack n) (.source id P N) path
      (.leaf record (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value)) x.transcript =
      SecondSourceCount.words (f n) (bucket K f n normal i) (fit K f n normal) value
        ((x.transcript.drop j).take N.rounds) at localWords
    rw [List.take_of_length_le len.le] at localWords
    exact congrArg (fun s : Finset Message => (s.card : ℝ≥0∞)) localWords
  rw [OwfCommit.ReachedParentCount.expect_congr μ _ score agrees]
  have h := SecondSourceCount.source_job_mean_lt K f n normal i D prior later id part value valueLight
    p (entry p rfl).2 (entry p rfl).1
  have lt : expect μ score < 25 := by
    simpa only [μ, freshJobs, PMF.bind_pure] using h
  exact lt.le.trans (by norm_num)

private theorem regular_second_width (l id : ℕ) :
    (secondSpec (regular K f n normal i l id)).outputWidth = ThresholdParameters.output n l := by
  cases l <;> rfl

/-- Every bad regular subtree of the selected copy has conditional mean
at most 32 from its actual second-phase entry. The fixed opening determines
which children are used before any of their fresh rows are drawn. -/
theorem mean_le (l id : ℕ) (path : List ℕ) (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) = prior ++ secondOrder (regular K f n normal i l id) ++ later)
    (site : AtPath (regular K f n normal i l id) (layout K f n normal i) path)
    (first : FirstTree) (bad : badAt (outside K f n normal i) (light K f n normal i)
      (regular K f n normal i l id) path first)
    (p : Option (Row D)) (entry : Entry K f n i D prior p) :
    expect (freshJobs D (R K f) n (secondOrder (regular K f n normal i l id)) (clockAt K f n i prior) p)
      (fun o => o.elim 0 fun x => ((wordsAt K f n normal i (slack n)
        (regular K f n normal i l id) path first x.transcript).card : ℝ≥0∞)) ≤ 32 := by
  induction l generalizing id path prior later first p with
  | zero =>
    cases first with
    | leaf record y =>
      change secondOrder (layout K f n normal i) = prior ++ [(id,leafSpec K f n normal i)] ++ later at part
      have sourcePart : secondOrder (layout K f n normal i) = prior ++ (id,leafSpec K f n normal i)::later := by
        simpa [List.append_assoc] using part
      exact source_mean_le K f n normal i D id (widths K f n normal i 0).1
        path record y bad prior later sourcePart p entry
    | parent => exact False.elim bad
  | succ l ih =>
    let P := (widths K f n normal i (l+1)).1
    let Q := (widths K f n normal i (l+1)).2
    let childId (a : Fin 7) := id+1+a.val*subtreeSize l
    let children (a : Fin 7) := regular K f n normal i l (childId a)
    have parentSite : AtPath (.parent id P Q 7 children) (layout K f n normal i) path := site
    have partition : secondOrder (layout K f n normal i) =
        prior ++ secondOrder (.parent id P Q 7 children) ++ later := part
    cases first with
    | leaf => exact False.elim bad
    | parent record arity opened =>
      have same : 7 = arity := by
        by_contra wrong
        change badAt (outside K f n normal i) (light K f n normal i)
          (.parent id P Q 7 children) path (.parent record arity opened) at bad
        simp [badAt,wrong] at bad
      subst arity
      have localMean : ChildMeans K f n normal i D children path opened prior p := by
        intro a mem x seen
        have badChild : badAt (outside K f n normal i) (light K f n normal i)
            (children a) (path ++ [a.val]) (opened a) :=
          (Finset.mem_filter.mp (SecondPhaseRawCut.firstBad_subset _ mem)).2
        let earlier := prior ++ beforeChild (childJobs children) a
        let remaining := afterChild (childJobs children) a ++ (id,Q)::later
        have childPart : secondOrder (layout K f n normal i) = earlier ++ secondOrder (children a) ++ remaining :=
          split_child children prior later partition a
        have clockBranch := reached K f n i D entry seen
        have atChild : Entry K f n i D earlier (some x) := by
          intro q same
          obtain rfl := Option.some.inj same
          exact clockBranch
        have bound := ih (childId a) (path ++ [a.val]) earlier remaining childPart
          (parentSite.childAt a) (opened a) badChild (some x) atChild
        simpa only [earlier,clockAt_append] using bound
      refine (parent_mean_le K f n normal i D children path opened P Q record prior later partition
        p entry localMean).trans ?_
      have size : (kept K f n normal i children path opened).card = outside K f n normal i path+1 :=
        keepChildren_card _ _ id P Q children path record opened bad
      have width (a : Fin 7) : childWidths children a = ThresholdParameters.output n l :=
        regular_second_width K f n normal i l (childId a)
      simpa only [tupleBound,width,Q] using second_internal_ceiling K f n normal i l id path site _ size
end
end OwfCommit.SecondRegularMean
