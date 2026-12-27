import OwfCommit.Binding.SecondPhase.SecondRegularMean
import OwfCommit.Binding.SecondPhase.SecondTreeSlices
import OwfCommit.Binding.SecondPhase.SecondRootBudget
import OwfCommit.Binding.SecondPhase.SecondJobInterval

/-! The root's two-output bound on the full scheduled second job sequence. -/
namespace OwfCommit.SecondRootCount
open NativeHonestTree NativeTreeProtocol NativeTape.Reader NativeSenderOpening PrivateStopping
open TwoPhaseCommitment HonestOpening CausalIH ParentCountingLaw SubtreeTupleLaw
open SecondTreeCover SecondTreeSlices SecondRootBudget
open scoped Classical ENNReal
open private OwfCommit.GuardedJobIH.bind_supported from OwfCommit.Binding.GuardedJobIH
noncomputable section
variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) {C : Circuit} (D : Recording C)
private abbrev sh := SourceCompletion.shape K f n normal i
private abbrev R := ExchangeGrammar.rule K f
private abbrev m := arity (F := F) n
private abbrev ch := child K f n normal i
private abbrev Q := root K f n normal i
private abbrev P := ThresholdParameters.rootSpec n (m (F := F) n) (threshold K f n normal i) (Nat.zero_lt_succ _) false
private abbrev start := clockAt K f n i []
private abbrev jobs := childJobs (ch K f n normal i)
private abbrev Light := lightAt K f n normal i (TreeSourceExtraction.heavySlack n)
private abbrev A := TreeCandidates.allowed K f n normal i
private abbrev stage (p : Option (Row D)) :=
  freshJobs D (R K f) n (prior K f n normal i) (start K f n i) p
private abbrev atChild (opened : Fin (m (F := F) n) → FirstTree) (a : Fin (m (F := F) n)) (q : Row D) :=
  wordsAt K f n normal i (TreeSourceExtraction.heavySlack n) (ch K f n normal i a) [a.val] (opened a) q.transcript
private abbrev keep (opened : Fin (m (F := F) n) → FirstTree) :=
  keepChildren (A K f n normal i) (Light K f n normal i) (ch K f n normal i) [] opened
private abbrev two := fun S : Finset Message => decide (2 ≤ S.card)
private abbrev scoreAt (first : FirstTree) (out : Option (Row D)) :=
  out.elim ∅ (fun x => wordsAt K f n normal i (TreeSourceExtraction.heavySlack n) (sh K f n normal i) [] first x.transcript)

def rate := ENNReal.ofReal (SecondPhaseRawCut.manuscriptRate (m (F := F) n) (ThresholdParameters.k n) 52
  ((Q K f n normal i).outputWidth + (Q K f n normal i).challenges))

private theorem regular_width (level id : ℕ) :
    (secondSpec (Shape.regular (RegularCandidateMean.widths K f n normal i) level id)).outputWidth =
      ThresholdParameters.output n level := by
  cases level <;> rfl

private theorem widths : (fun a => (secondSpec (ch K f n normal i a)).outputWidth) = width (F := F) n := by
  funext a
  rw [show (secondSpec (ch K f n normal i a)).outputWidth = ThresholdParameters.output n (ThresholdParameters.depth n)
    from regular_width K f n normal i _ _]
  simp [ThresholdParameters.output,SecondRootBudget.width]

private theorem whole : secondOrder (sh K f n normal i) =
    [] ++ secondOrder (.parent 0 (P K f n normal i) (Q K f n normal i) (m (F := F) n) (ch K f n normal i)) ++ [] := by
  simp only [List.nil_append,List.append_nil]
  rfl

/-- The root bound uses the selected children at their actual entry rows.
The number of possible subsets does not enter the second-phase estimate. -/
theorem of_children (record : NodeRecord) (opened : Fin (m (F := F) n) → FirstTree)
    (bad : SecondThresholdEvent.badAt (A K f n normal i) (Light K f n normal i)
      (sh K f n normal i) [] (.parent record _ opened))
    (p : Option (Row D)) (entered : ∀ x, p = some x → x.transcript.length = start K f n i ∧
      (x.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true])
    (localMean : ∀ a ∈ keep K f n normal i opened, ∀ x,
      some x ∈ (freshJobs D (R K f) n (beforeChild (jobs K f n normal i) a) (start K f n i) p).support →
      expect (freshJobs D (R K f) n (jobs K f n normal i a)
        (start K f n i + clock (beforeChild (jobs K f n normal i) a)) (some x))
        (fun o => o.elim 0 fun y => ((atChild K f n normal i D opened a y).card : ℝ≥0∞)) ≤ 32) :
    (((freshJobs D (R K f) n (secondOrder (sh K f n normal i)) (start K f n i) p).map
      (two ∘ scoreAt K f n normal i D (.parent record _ opened))) true) ≤ rate K f n normal i := by
  let μ := stage K f n normal i D p
  let chosen := keep K f n normal i opened
  let lists (x : Row D) (a : Fin (m (F := F) n)) := atChild K f n normal i D opened a x
  let β := (threshold K f n normal i).val
  have size : chosen.card = β+1 := keepChildren_card _ _ 0 (P K f n normal i) (Q K f n normal i)
    (ch K f n normal i) [] record opened bad
  have room : β < m (F := F) n := by
    have h := Finset.card_le_univ chosen
    simp only [Fintype.card_fin] at h
    change chosen.card ≤ m (F := F) n at h
    omega
  have entry (q : Row D) (seen : some q ∈ μ.support) := SecondRegularMean.reached K f n i D (prior := []) (block := prior K f n normal i) entered seen
  have fixed := SecondRegularMean.tuple_mean_le K f n normal i D (ch K f n normal i) [] opened
    (P K f n normal i) (Q K f n normal i) [] [] (whole K f n normal i) p entered localMean
  unfold SecondRegularMean.tupleBound at fixed
  change (expect μ (fun o => o.elim 0 (fun x =>
    ((SecondTupleCount.fixedTuples (fun a => (secondSpec (ch K f n normal i a)).outputWidth)
      chosen (lists x)).card : ℝ≥0∞)))) ≤
    ∏ a, if a ∈ chosen then 32 else (2 : ℝ≥0∞)^(secondSpec (ch K f n normal i a)).outputWidth at fixed
  simp_rw [show ∀ a, (secondSpec (ch K f n normal i a)).outputWidth = SecondRootBudget.width (F := F) n a
    from congrFun (widths K f n normal i)] at fixed
  have ceiling := native_job_bound K f n normal i D chosen lists μ room
    (fun q seen => ⟨(entry q seen).2,(entry q seen).1⟩)
  have amount : expect μ (fun o => (tupleCount n D chosen lists o : ℝ≥0∞)) ≤
      (32 : ℝ≥0∞)^(β+1) * 2^((m (F := F) n-β-1)*ThresholdParameters.k n) := by
    refine le_trans ?_ (fixed.trans_eq ?_)
    · apply le_of_eq
      apply congrArg (expect μ)
      funext o
      cases o with
      | none => simp [tupleCount]
      | some x =>
        exact congrArg (fun w : Fin (m (F := F) n) → ℕ =>
          ((SecondTupleCount.fixedTuples w chosen (lists x)).card : ℝ≥0∞)) (widths K f n normal i).symm
    · rw [Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,
        ← Finset.sdiff_eq_filter]
      change _ * (∏ _a ∈ _, (2 : ℝ≥0∞)^ThresholdParameters.k n) = _
      rw [Finset.prod_const, ← pow_mul, Finset.card_sdiff_of_subset (Finset.subset_univ chosen)]
      simp only [Finset.card_univ,Fintype.card_fin,size]
      rw [Nat.mul_comm (ThresholdParameters.k n)]
      congr 2
  have partition : secondOrder (sh K f n normal i) = prior K f n normal i ++ [(0,Q K f n normal i)] := rfl
  have native : (freshJobs D (R K f) n (secondOrder (sh K f n normal i)) (start K f n i) p).map
      (scoreAt K f n normal i D (.parent record _ opened)) =
      μ.bind (SecondRootBudget.rootWords K f n normal i D chosen lists) := by
    rw [partition,freshJobs_append,PMF.map_bind]
    apply OwfCommit.GuardedJobIH.bind_supported
    intro q seen
    rcases q with _ | q
    · simp [freshJobs_none,SecondRootBudget.rootWords,PMF.pure_map,scoreAt]
    · simp only [freshJobs,PMF.bind_pure]
      have localLaw := parent_jobWords K f n normal i (TreeSourceExtraction.heavySlack n) D
        (P K f n normal i) (Q K f n normal i) (ch K f n normal i) [] record opened [] []
        (whole K f n normal i) q (entry q seen).1.ge
      simp only [List.nil_append,widths K f n normal i] at localLaw
      have time := clockAt_append K f n i [] (prior K f n normal i)
      rw [List.nil_append] at time
      rw [← time]
      exact localLaw
  rw [← PMF.map_comp,native]
  exact ceiling amount

/-- For every fixed bad first opening and conditional sender row, all
compatible root indices on the second wire are counted together. -/
theorem all_support (first : FirstTree)
    (bad : SecondThresholdEvent.badAt (A K f n normal i) (Light K f n normal i)
      (sh K f n normal i) [] first)
    (p : Option (Row D)) (entry : SecondRegularMean.Entry K f n i D [] p) :
    (((freshJobs D (R K f) n (secondOrder (sh K f n normal i)) (start K f n i) p).map
      (two ∘ scoreAt K f n normal i D first)) true) ≤ rate K f n normal i := by
  cases first with
  | leaf record value => exact False.elim bad
  | parent record arity opened =>
    have matchArity : m (F := F) n = arity := by
      by_contra wrong
      change SecondThresholdEvent.badAt _ _ (.parent 0 (P K f n normal i) (Q K f n normal i)
        (m (F := F) n) (ch K f n normal i)) [] (.parent record arity opened) at bad
      simp [SecondThresholdEvent.badAt,wrong] at bad
    subst arity
    apply of_children K f n normal i D record opened bad p entry
    intro a selected x seen
    let blocks := jobs K f n normal i
    let before := beforeChild blocks a
    let after := afterChild blocks a ++ [(0,Q K f n normal i)]
    have part : secondOrder (sh K f n normal i) = before ++ secondOrder (ch K f n normal i a) ++ after := by
      simpa [blocks,before,after] using split_child (ch K f n normal i) [] [] (whole K f n normal i) a
    have site : ReachedParentCount.AtPath (.parent 0 (P K f n normal i) (Q K f n normal i)
        (m (F := F) n) (ch K f n normal i)) (sh K f n normal i) [] := .here
    have childBad := (Finset.mem_filter.mp (SecondPhaseRawCut.firstBad_subset _ selected)).2
    have time := SecondRegularMean.reached K f n i D (prior := []) (block := before) entry seen
    have childEntry : SecondRegularMean.Entry K f n i D before (some x) := by
      intro q eq
      cases eq
      simpa only [List.nil_append] using time
    have bound := SecondRegularMean.mean_le K f n normal i D (ThresholdParameters.depth n)
      (1+a.val*subtreeSize (ThresholdParameters.depth n)) [a.val] before after part (site.childAt a) (opened a)
      childBad (some x) childEntry
    have clock := clockAt_append K f n i [] before
    rw [List.nil_append] at clock
    simpa only [clock] using bound

end
end OwfCommit.SecondRootCount
