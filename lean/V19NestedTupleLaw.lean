import V19ParentStep
import V19SubtreeTupleLaw

/-! Conditional tuple bounds at any parent in the native postorder. -/
namespace OwfCommit.V19NestedTupleLaw

open TwoPhaseCommitment NativeHonestTree NativeTape.Reader NativeTreeProtocol NativeSenderOpening
open V19PrivateStopping V19ParentCountingLaw V19SubtreeTupleLaw V19TreeCandidates
open V19CausalIH V19ParentLabels V19GuardedJobIH V19ReachedParentCount
open scoped Classical ENNReal

open private OwfCommit.V19SubtreeTupleLaw.uniform_caps from V19SubtreeTupleLaw
open private OwfCommit.V19ReachedParentCount.AtPath.parentBlock from V19ReachedParentCount

noncomputable section

private theorem parentBlock_atPath {node outer : Shape} {path : List ℕ} (atNode : AtPath node outer path) :
    ∃ before after, firstParents outer = before ++ firstParents node ++ after :=
  OwfCommit.V19ReachedParentCount.AtPath.parentBlock atNode

/-- The parents within a subtree occupy one contiguous block, also at
positive depth in the enclosing tree. -/
theorem _root_.OwfCommit.V19ReachedParentCount.AtPath.jobSplit
    {node outer : Shape} {path : List ℕ} (atNode : AtPath node outer path) :
    ∃ before after, firstParents outer = before ++ firstParents node ++ after :=
  parentBlock_atPath atNode

theorem _root_.OwfCommit.V19ReachedParentCount.AtPath.descend {node outer lower : Shape} {path subpath : List ℕ}
    (atNode : V19ReachedParentCount.AtPath node outer path)
    (atLower : V19ReachedParentCount.AtPath lower node subpath) :
    V19ReachedParentCount.AtPath lower outer (path ++ subpath) := by
  induction atNode with
  | here => exact atLower
  | child id N N' children a _ ih => exact .child id N N' children a ih

theorem _root_.OwfCommit.V19ReachedParentCount.AtPath.childAt {outer : Shape} {path : List ℕ} {m id : ℕ} {N N' : NodeSpec}
    {children : Fin m → Shape} (atNode : V19ReachedParentCount.AtPath (.parent id N N' m children) outer path)
    (a : Fin m) : V19ReachedParentCount.AtPath (children a) outer (path ++ [a.val]) :=
  AtPath.descend atNode (.child id N N' children a .here)

private theorem sources_subset {node outer : Shape} {path : List ℕ}
    (atNode : V19ReachedParentCount.AtPath node outer path) :
    firstSources node ⊆ firstSources outer := by
  induction atNode with
  | here => exact fun _ mem => mem
  | child id N N' children a _ ih =>
    intro job mem
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,ih mem⟩

abbrev childBlocks {m : ℕ} (children : Fin m → Shape) : Fin m → Jobs :=
  fun a => firstParents (children a)

abbrev childrenJobs {m : ℕ} (children : Fin m → Shape) : Jobs :=
  (List.ofFn (childBlocks children)).flatten

/-- After the nested child blocks comes the selected parent's single job. -/
theorem parent_partition {outer : Shape} {m id : ℕ} {N N' : NodeSpec} {children : Fin m → Shape}
    {before after : Jobs}
    (partition : firstParents outer = before ++ firstParents (.parent id N N' m children) ++ after) :
    firstParents outer = (before ++ childrenJobs children) ++ (id,N) :: after := by
  simpa [firstParents, List.append_assoc] using partition

/-- The child's own subtree begins after the previous siblings and ends
before the remaining siblings and the parent's local job. -/
theorem child_partition {outer : Shape} {m id : ℕ} {N N' : NodeSpec} {children : Fin m → Shape}
    {before after : Jobs}
    (partition : firstParents outer = before ++ firstParents (.parent id N N' m children) ++ after)
    (a : Fin m) :
    firstParents outer = (before ++ beforeChild (childBlocks children) a) ++ firstParents (children a) ++
      (afterChild (childBlocks children) a ++ (id,N) :: after) := by
  have block := child_cut (childBlocks children) a
  rw [throughChild_eq] at block
  simpa only [childrenJobs, ← block, List.append_assoc] using parent_partition partition

private theorem clock_append (left right : Jobs) : clock (left++right) = clock left + clock right := by
  simp [clock]

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true)
  (i : Fin ((V19Grid.schedule K f).copies.count n))

private abbrev R := V19Abort.rule K f
private abbrev layout := V19SourceClock.shape K f n normal i
private abbrev sourceCut := V19FreshParent.sourceCut K f n normal i
private abbrev offset := i.val * (V19Grid.schedule K f).copies.span n

theorem jobClock_append (before jobs : Jobs) :
    jobClock K f n normal i (before++jobs) = jobClock K f n normal i before + clock jobs := by
  simp only [jobClock, clock_append, Nat.add_assoc]

theorem freshJobs_atClock (before jobs : Jobs) (q : Row D)
    (atClock : q.transcript.length = jobClock K f n normal i before) {out : Row D}
    (seen : some out ∈ (freshJobs D (R K f) n jobs (jobClock K f n normal i before) (some q)).support) :
    out.transcript.length = jobClock K f n normal i (before ++ jobs) := by
  obtain ⟨start,extension,same,history,_,length⟩ := freshJobs_extension D (R K f) n jobs _ seen
  obtain rfl := Option.some.inj same
  rw [history,List.length_append,length,atClock,jobClock_append]

variable {m id : ℕ} {N N' : NodeSpec} (children : Fin m → Shape) (path : List ℕ)

/-- Evaluate one actual child list on a row of the enclosing copy. The
child path is the parent's path followed by its public ordinal. -/
abbrev childWords (saved : Transcript → D.Memory → ℕ → Finset Message) (a : Fin m) (p : Row D) : Finset Message :=
  V19ParentStep.wordsAt K f D n normal i saved (children a) (path ++ [a.val]) p

/-- Leaf children take no parent jobs. Filtering a fixed source list by
the leaf's width preserves its bound of two. -/
theorem source_child_mean_le_two (lists : ℕ → Finset Message) (a : Fin m)
    {source : ℕ} {P Q : NodeSpec} (leaf : children a = .source source P Q)
    (small : (lists source).card ≤ 2) (j : ℕ) (p : Row D) :
    expect (freshJobs D (R K f) n (firstParents (children a)) j (some p))
      (fun o => o.elim 0 fun x => ((childWords K f D n normal i children path (fun _ _ => lists) a x).card : ℝ≥0∞)) ≤ 2 := by
  have jobs : firstParents (children a) = [] := by rw [leaf]; rfl
  rw [jobs, freshJobs, expect_pure]
  simp only [Option.elim_some, childWords, V19ParentStep.wordsAt, leaf, candidates]
  exact_mod_cast (Finset.card_filter_le ..).trans small

theorem freshJobs_split {before after : Jobs}
    (partition : firstParents (layout K f n normal i) = before ++ firstParents (.parent id N N' m children) ++ after)
    (p : Option (Row D)) :
    freshJobs D (R K f) n (firstParents (layout K f n normal i)) (sourceCut K f n normal i) p =
      (freshJobs D (R K f) n before (sourceCut K f n normal i) p).bind fun row =>
        (freshJobs D (R K f) n (childrenJobs children) (jobClock K f n normal i before) row).bind fun parent =>
          (freshJobs D (R K f) n [(id,N)] (jobClock K f n normal i (before ++ childrenJobs children)) parent).bind
            (freshJobs D (R K f) n after (jobClock K f n normal i (before ++ childrenJobs children) + N.rounds)) := by
  rw [parent_partition partition, at_job, freshJobs_append, PMF.bind_bind]
  simp only [freshJobs, PMF.bind_pure]

/-- The actual distribution before the selected parent's first row is the
source-cut continuation through earlier jobs and these child blocks. -/
theorem native_before_parent {before after : Jobs}
    (partition : firstParents (layout K f n normal i) = before ++ firstParents (.parent id N N' m children) ++ after)
    (leaf : V19FreshParent.LeafPast K f n normal i) (p : Option (Row D))
    (atSource : ∀ x, p = some x → x.transcript.length = sourceCut K f n normal i) :
    ((PMF.uniformOfFintype (V19FreshParent.Parents K f n normal i)).bind fun parent =>
      V19OrderedSuffix.interval (V19Grid.schedule K f) n D (R K f)
        (V19FreshParent.tape K f n normal i leaf parent) (sourceCut K f n normal i) p
        (clock (before ++ childrenJobs children))) =
      (freshJobs D (R K f) n before (sourceCut K f n normal i) p).bind
        (freshJobs D (R K f) n (childrenJobs children) (jobClock K f n normal i before)) := by
  rw [native_job_prefix K f D (R K f) n normal i (before ++ childrenJobs children) ((id,N)::after)
    (parent_partition partition) leaf p atSource, freshJobs_append]

/-- Split the physical prefix mixture from the source cut without
conditioning away aborted rows or changing its classical weights. -/
theorem reachedPrefix_append_eq {H : Type} (choose : Predicate D (V19Grid.schedule K f) n)
    (active : Active (V19Grid.schedule K f) n) (context : Transcript → D.Memory → H)
    (before chunk after : Jobs) (id : ℕ) (N : NodeSpec)
    (partition : firstParents (layout K f n normal i) = (before++chunk) ++ (id,N) :: after) :
    reachedPrefix K f D n normal i (before++chunk) choose active context =
      (reachedPrefix K f D n normal i before choose active context).bind fun
        | none => PMF.pure none
        | some (_,p) => (freshJobs D (R K f) n chunk (jobClock K f n normal i before) (some p)).map
            (Option.map fun q => (context q.transcript q.memory,q)) := by
  have earlier : V19ParentJobCoins.jobs K f n normal i = before ++ (chunk ++ (id,N) :: after) := by
    simpa only [List.append_assoc] using partition
  have nonempty : chunk ++ (id,N) :: after ≠ [] := by simp
  obtain ⟨next,tail,cut⟩ := List.exists_cons_of_ne_nil nonempty
  rw [cut] at earlier
  rcases next with ⟨nextId,nextSpec⟩
  rw [reachedPrefix_eq K f D n normal i (before++chunk) after id N choose active context partition,
    reachedPrefix_eq K f D n normal i before tail nextId nextSpec choose active context earlier]
  simp only [freshJobs_append, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
  congr 1
  funext leaf
  congr 1
  funext row
  congr 1
  funext x
  rcases x with _ | x
  · simp [freshJobs_none, PMF.pure_map]
  · rfl

private theorem child_words_retained {before after : Jobs}
    (partition : firstParents (layout K f n normal i) = before ++ firstParents (.parent id N N' m children) ++ after)
    (atNode : V19ReachedParentCount.AtPath (.parent id N N' m children) (layout K f n normal i) path)
    (saved : Transcript → D.Memory → ℕ → Finset Message)
    (saved_append : ∀ t tail mem, sourceCut K f n normal i ≤ t.length → saved (t++tail) mem = saved t mem)
    (p : Option (Row D)) (atStart : ∀ q, p = some q → q.transcript.length = jobClock K f n normal i before)
    (a : Fin m) {mid last : Row D}
    (reached : some mid ∈ (freshJobs D (R K f) n (throughChild (childBlocks children) a)
      (jobClock K f n normal i before) p).support)
    (finish : some last ∈ (freshJobs D (R K f) n (afterChild (childBlocks children) a)
      (jobClock K f n normal i before + clock (throughChild (childBlocks children) a)) (some mid)).support) :
    childWords K f D n normal i children path saved a mid = childWords K f D n normal i children path saved a last := by
  let through := throughChild (childBlocks children) a
  let prior := before ++ through
  let later := afterChild (childBlocks children) a ++ (id,N) :: after
  have jobs : firstParents (layout K f n normal i) = prior ++ later := by
    simpa only [prior, through, later, throughChild_eq, ← List.append_assoc] using child_partition partition a
  have complete (k : ℕ) (member : k ∈ (children a).ids) :
      k ∈ (firstSources (layout K f n normal i) ++ prior).map Prod.fst := by
    have present := (id_in_firstJobs (children a) k).mp member
    rw [List.map_append,List.mem_append] at present ⊢
    rcases present with src | par
    · obtain ⟨job,seen,rfl⟩ := List.mem_map.mp src
      exact Or.inl (List.mem_map.mpr ⟨job,sources_subset (AtPath.childAt atNode a) seen,rfl⟩)
    · apply Or.inr
      have prefix_eq : prior = (before ++ beforeChild (childBlocks children) a) ++ firstParents (children a) := by
        simp only [prior,through,throughChild_eq,List.append_assoc]
      rw [prefix_eq,List.map_append,List.mem_append]
      exact Or.inr par
  obtain ⟨start,tail,was,history,_,length⟩ := freshJobs_extension D (R K f) n _ _ reached
  have time : mid.transcript.length = jobClock K f n normal i prior := by
    rw [history,List.length_append,length,atStart start was]
    exact (jobClock_append K f n normal i before through).symm
  have allJobs : firstSources (layout K f n normal i) ++ firstParents (layout K f n normal i) =
      (firstSources (layout K f n normal i) ++ prior) ++ later := by
    exact (congrArg (firstSources (layout K f n normal i) ++ ·) jobs).trans (List.append_assoc ..).symm
  have endTime : offset K f n i + clock (firstSources (layout K f n normal i) ++ prior) ≤ mid.transcript.length := by
    rw [time, clock_append]
    change offset K f n i + (clock (firstSources (layout K f n normal i)) + clock prior) ≤
      (offset K f n i + clock (firstSources (layout K f n normal i))) + clock prior
    omega
  have stable : ∀ tail, saved (mid.transcript++tail) mid.memory = saved mid.transcript mid.memory := fun tail =>
    saved_append _ tail _ (by rw [time]; exact Nat.le_add_right ..)
  exact (child_candidates_freshJobs D (R K f) n _ _ _ _ _ saved _ _ allJobs complete
    (offset K f n i) endTime stable _ _ finish).symm

/-- A common bound for any child widths and conditional caps, with the
original aborted branch and the actual list read at the parent entry. -/
theorem subtree_tuple_mean_le {before after : Jobs}
    (partition : firstParents (layout K f n normal i) = before ++ firstParents (.parent id N N' m children) ++ after)
    (atNode : AtPath (.parent id N N' m children) (layout K f n normal i) path)
    (saved : Transcript → D.Memory → ℕ → Finset Message)
    (saved_append : ∀ t tail mem, sourceCut K f n normal i ≤ t.length → saved (t++tail) mem = saved t mem)
    (free : V19TreeCandidates.allowed K f n normal i path ≤ m) (cap : Fin m → ℝ≥0∞)
    (p : Option (Row D)) (atStart : ∀ q, p = some q → q.transcript.length = jobClock K f n normal i before)
    (localMean : ∀ a r, some r ∈ (freshJobs D (R K f) n (beforeChild (childBlocks children) a)
        (jobClock K f n normal i before) p).support →
      expect (freshJobs D (R K f) n (firstParents (children a))
          (jobClock K f n normal i before + clock (beforeChild (childBlocks children) a)) (some r))
        (fun o => o.elim 0 fun x => ((childWords K f D n normal i children path saved a x).card : ℝ≥0∞)) ≤ cap a) :
    let v := V19TreeCandidates.allowed K f n normal i path
    expect (freshJobs D (R K f) n (childrenJobs children) (jobClock K f n normal i before) p)
      (fun o => o.elim 0 fun x =>
        ((earlierTuples K f D n normal i children path saved (x.transcript,x.memory)).card : ℝ≥0∞)) ≤
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard v,
        ∏ a, if a ∈ U then (2 : ℝ≥0∞)^((firstSpec (children a)).outputWidth) else cap a := by
  let block := childBlocks children
  let j := jobClock K f n normal i before
  let observe := childWords K f D n normal i children path saved
  let v := V19TreeCandidates.allowed K f n normal i path
  have condition := conditional_of_prefix D (R K f) n block observe cap j p localMean
  change expect (freshJobs D (R K f) n (childrenJobs children) j p) (fun o => o.elim 0 fun x =>
      ((thresholdTuples (fun a => (firstSpec (children a)).outputWidth) v (fun a => observe a x)).card : ℝ≥0∞)) ≤ _
  rw [← expect_record_eq D (R K f) n block observe j p
    (fun lists => ((thresholdTuples (fun a => (firstSpec (children a)).outputWidth) v lists).card : ℝ≥0∞))]
  · exact record_threshold_le _ D (R K f) n block observe cap v free j p condition
  · intro a mid last reached finish
    exact child_words_retained K f D n normal i children path partition atNode saved saved_append p atStart a reached finish

/-- The conditional tuple bound at an arbitrary reached parent. The induction
hypothesis bounds each child from its actual start time by 32. -/
theorem threshold_le_of_saved_append {before after : Jobs}
    (partition : firstParents (layout K f n normal i) = before ++ firstParents (.parent id N N' m children) ++ after)
    (atNode : V19ReachedParentCount.AtPath (.parent id N N' m children) (layout K f n normal i) path)
    (saved : Transcript → D.Memory → ℕ → Finset Message)
    (saved_append : ∀ t tail mem, sourceCut K f n normal i ≤ t.length → saved (t++tail) mem = saved t mem)
    (k : ℕ) (width : (fun a => (firstSpec (children a)).outputWidth) = fun _ => k)
    (free : V19TreeCandidates.allowed K f n normal i path ≤ m)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i before)
    (localMean : ∀ a (r : Row D),
      r.transcript.length = jobClock K f n normal i (before ++ beforeChild (childBlocks children) a) →
      expect (freshJobs D (R K f) n (firstParents (children a))
          (jobClock K f n normal i (before ++ beforeChild (childBlocks children) a)) (some r))
        (fun o => o.elim 0 fun x => ((childWords K f D n normal i children path saved a x).card : ℝ≥0∞)) ≤ 32) :
    let v := V19TreeCandidates.allowed K f n normal i path
    expect (freshJobs D (R K f) n (childrenJobs children) (jobClock K f n normal i before) (some q))
      (fun o => o.elim 0 fun x =>
        ((earlierTuples K f D n normal i children path saved (x.transcript,x.memory)).card : ℝ≥0∞)) ≤
      (m.choose v : ℝ≥0∞) * ((32 : ℝ≥0∞)^(m-v) * (2 : ℝ≥0∞)^(v*k)) := by
  dsimp only
  have start (r : Row D) (same : some q = some r) :
      r.transcript.length = jobClock K f n normal i before := by
    cases same
    exact atClock
  have bound := subtree_tuple_mean_le K f D n normal i children path partition atNode saved saved_append free
    (fun _ => 32) (some q) start (by
      intro a r live
      have time := freshJobs_atClock K f D n normal i before (beforeChild (childBlocks children) a) q atClock live
      simpa only [jobClock_append] using localMean a r time)
  refine bound.trans_eq ?_
  have same (a : Fin m) : (firstSpec (children a)).outputWidth = k := congrFun width a
  simp_rw [same]
  exact OwfCommit.V19SubtreeTupleLaw.uniform_caps _ _

/-- Fixed source lists need only be fixed at the subtree's entry. Any
pointwise size bound on these lists can be used at leaves of the induction. -/
theorem threshold_le {before after : Jobs}
    (partition : firstParents (layout K f n normal i) = before ++ firstParents (.parent id N N' m children) ++ after)
    (atNode : V19ReachedParentCount.AtPath (.parent id N N' m children) (layout K f n normal i) path)
    (lists : ℕ → Finset Message)
    (k : ℕ) (width : (fun a => (firstSpec (children a)).outputWidth) = fun _ => k)
    (free : V19TreeCandidates.allowed K f n normal i path ≤ m)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i before) :
    let saved := fun (_ : Transcript) (_ : D.Memory) => lists
    let v := V19TreeCandidates.allowed K f n normal i path
    (∀ a (r : Row D),
      r.transcript.length = jobClock K f n normal i (before ++ beforeChild (childBlocks children) a) →
      expect (freshJobs D (R K f) n (firstParents (children a))
          (jobClock K f n normal i (before ++ beforeChild (childBlocks children) a)) (some r))
        (fun o => o.elim 0 fun x => ((childWords K f D n normal i children path saved a x).card : ℝ≥0∞)) ≤ 32) →
    expect (freshJobs D (R K f) n (childrenJobs children) (jobClock K f n normal i before) (some q))
      (fun o => o.elim 0 fun x =>
        ((earlierTuples K f D n normal i children path saved (x.transcript,x.memory)).card : ℝ≥0∞)) ≤
      (m.choose v : ℝ≥0∞) * ((32 : ℝ≥0∞)^(m-v) * (2 : ℝ≥0∞)^(v*k)) := by
  dsimp only
  exact threshold_le_of_saved_append K f D n normal i children path partition atNode (fun _ _ => lists)
    (fun _ _ _ _ => rfl) k width free q atClock

end Native

end
end OwfCommit.V19NestedTupleLaw
