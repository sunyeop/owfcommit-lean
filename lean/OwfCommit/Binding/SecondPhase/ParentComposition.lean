import OwfCommit.Binding.SecondPhase.ParentBudget
import OwfCommit.Trees.ParentStep
import OwfCommit.Extraction.NestedTupleLaw

/-! Compose child subtree estimates with the next native parent job. -/
namespace OwfCommit.ParentComposition

open NativeTape.Reader NativeHonestTree NativeTreeProtocol NativeSenderOpening PrivateStopping
open CausalIH GuardedJobIH ReachedParentCount ParentCountingLaw SubtreeTupleLaw
open TreeCandidates ParentLabels
open scoped Classical ENNReal

open private OwfCommit.SubtreeTupleLaw.expect_mono_support from OwfCommit.Trees.SubtreeTupleLaw
open private OwfCommit.ParentBudget.affine_expect from OwfCommit.Binding.SecondPhase.ParentBudget

noncomputable section

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) {C : Circuit} (D : Recording C)
  (saved : Transcript → D.Memory → ℕ → Finset Message)
  {arity : ℕ} (id : ℕ) (N N' : NodeSpec) (children : Fin arity → Shape)
  (path : List ℕ) (prior later : Jobs)

private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev sourceCut := SourceCompletion.boundary K f n normal i
private abbrev R := ExchangeGrammar.rule K f
private abbrev jobs := NestedTupleLaw.childBlocks children
private abbrev block := NestedTupleLaw.childrenJobs children
private abbrev j := jobClock K f n normal i prior
private abbrev allowance := allowed K f n normal i path
private abbrev widths := fun a : Fin arity => (firstSpec (children a)).outputWidth
private abbrev observe (a : Fin arity) :=
  NestedTupleLaw.childWords K f D n normal i children path saved a

/-- Every conditional child bound refers to a live posterior on the original
preceding sibling blocks. The child score is the list at its own endpoint. -/
def ChildMeans (cap : Fin arity → ℝ≥0∞) (p : Option (Row D)) : Prop :=
  ∀ a x, some x ∈ (freshJobs D (R K f) n (beforeChild (jobs children) a) (j K f n normal i prior) p).support →
    expect (freshJobs D (R K f) n (jobs children a)
      (j K f n normal i prior + clock (beforeChild (jobs children) a)) (some x))
      (fun o => o.elim 0 fun y => ((observe K f n normal i D saved children path a y).card : ℝ≥0∞))
      ≤ cap a

/-- The elementary symmetric sum of the child caps and the free fields. -/
def tupleBudget (v : ℕ) (cap : Fin arity → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ U ∈ (Finset.univ : Finset (Fin arity)).powersetCard v,
    ∏ a, if a ∈ U then (2 : ℝ≥0∞)^(widths children a) else cap a

/-- Split the actual parent list at the last job of this subtree. -/
theorem parent_partition
    (partition : firstParents (layout K f n normal i) =
      prior ++ firstParents (.parent id N N' arity children) ++ later) :
    ParentJobCoins.jobs K f n normal i = (prior ++ block children) ++ (id,N) :: later :=
  NestedTupleLaw.parent_partition partition

/-- A subtree's child blocks supply the tuple mean on their actual terminal
row. Completing a later sibling preserves the already finished child list. -/
theorem subtree_tuple_mean_le
    (partition : firstParents (layout K f n normal i) =
      prior ++ firstParents (.parent id N N' arity children) ++ later)
    (atNode : AtPath (.parent id N N' arity children) (layout K f n normal i) path)
    (stable : ∀ (t : Transcript) m tail, sourceCut K f n normal i ≤ t.length →
      saved (t ++ tail) m = saved t m)
    (hv : allowance K f n normal i path ≤ arity) (cap : Fin arity → ℝ≥0∞)
    (p : Option (Row D)) (atStart : ∀ x, p = some x → x.transcript.length = j K f n normal i prior)
    (localMean : ChildMeans K f n normal i D saved children path prior cap p) :
    expect (freshJobs D (R K f) n (block children) (j K f n normal i prior) p)
      (fun o => o.elim 0 fun y =>
        ((thresholdTuples (widths children) (allowance K f n normal i path)
          (fun a => observe K f n normal i D saved children path a y)).card : ℝ≥0∞))
      ≤ tupleBudget children (allowance K f n normal i path) cap :=
  NestedTupleLaw.subtree_tuple_mean_le K f D n normal i children path partition atNode saved
    (fun t tail mem reached => stable t mem tail reached) hv cap p atStart localMean

/-- The actual parent count at the subtree endpoint is bounded by the
conditional child means, after executing all of its jobs in order. -/
theorem subtree_mean_le
    (partition : firstParents (layout K f n normal i) =
      prior ++ firstParents (.parent id N N' arity children) ++ later)
    (atNode : AtPath (.parent id N N' arity children) (layout K f n normal i) path)
    (stable : ∀ (t : Transcript) m tail, sourceCut K f n normal i ≤ t.length →
      saved (t ++ tail) m = saved t m)
    (hv : allowance K f n normal i path ≤ arity) (cap : Fin arity → ℝ≥0∞)
    (p : Option (Row D)) (atStart : ∀ x, p = some x → x.transcript.length = j K f n normal i prior)
    (localMean : ChildMeans K f n normal i D saved children path prior cap p) :
    expect (freshJobs D (R K f) n (firstParents (.parent id N N' arity children))
      (j K f n normal i prior) p)
      (fun o => o.elim 0 fun y => ((ParentStep.wordsAt K f D n normal i
        (saved) (.parent id N N' arity children) path y).card : ℝ≥0∞))
      ≤ 24 + ((2 : ℝ≥0∞)^(N.outputWidth+1) / 2^N.hashWidth) *
        tupleBudget children (allowance K f n normal i path) cap := by
  let start := j K f n normal i prior
  let cut := start + clock (block children)
  let batches := freshJobs D (R K f) n (block children) start p
  let score (o : Option (Row D)) : ℝ≥0∞ :=
    o.elim 0 fun y => ((ParentStep.wordsAt K f D n normal i
      (saved) (.parent id N N' arity children) path y).card : ℝ≥0∞)
  let tupleCount (o : Option (Row D)) : ℝ≥0∞ :=
    o.elim 0 fun y => ((thresholdTuples (widths children) (allowance K f n normal i path)
      (fun a => observe K f n normal i D saved children path a y)).card : ℝ≥0∞)
  let rate : ℝ≥0∞ := (2 : ℝ≥0∞)^(N.outputWidth+1) / 2^N.hashWidth
  have clock_eq : cut = jobClock K f n normal i (prior ++ block children) := by
    exact (NestedTupleLaw.jobClock_append K f n normal i prior (block children)).symm
  have step_bound (o) (live : o ∈ batches.support) :
      expect (freshJobs D (R K f) n [(id,N)] cut o) score ≤ 24 + rate * tupleCount o := by
    rcases o with _ | q
    · rw [freshJobs_none,expect_pure]
      exact zero_le
    obtain ⟨old,tail,was,history,_,length⟩ := freshJobs_extension D (R K f) n _ _ live
    have atClock : q.transcript.length = cut := by
      rw [history,List.length_append,atStart old was,length]
    have pastSources : sourceCut K f n normal i ≤ q.transcript.length := by
      rw [atClock]
      change _ ≤ sourceCut K f n normal i + clock prior + clock (block children)
      omega
    simp only [freshJobs, PMF.bind_pure, clock_eq]
    exact ParentStep.mean_le K f D n normal i (prior ++ block children) later id N N' children path
      (saved)
      (parent_partition K f n normal i id N N' children prior later partition) atNode q
      (atClock.trans clock_eq) (fun tail => stable q.transcript q.memory tail pastSources)
  change expect (freshJobs D (R K f) n (block children ++ [(id,N)]) start p) score ≤ _
  rw [freshJobs_append,expect_bind]
  refine (OwfCommit.SubtreeTupleLaw.expect_mono_support batches step_bound).trans ?_
  rw [OwfCommit.ParentBudget.affine_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (subtree_tuple_mean_le K f n normal i D saved
      id N N' children path prior later partition atNode stable hv cap p atStart localMean) zero_le)

end
end OwfCommit.ParentComposition
