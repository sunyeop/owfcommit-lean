import OwfCommit.Recording.HeavySources.BottomParent
import OwfCommit.Binding.SecondPhase.ParentComposition

/-!
# Expected candidate counts on regular subtrees

The level of a node and its place in the execution determine the widths and conditioning
history used in the induction.
-/
namespace OwfCommit.RegularCandidateMean

open NativeHonestTree NativeTape.Reader NativeTreeProtocol NativeSenderOpening PrivateStopping
open CausalIH ReachedParentCount GuardedJobIH TreeCandidates SubtreeTupleLaw
open scoped Classical ENNReal

open private OwfCommit.BottomParent.balanced_native OwfCommit.BottomParent.height_native
  OwfCommit.BottomParent.height_atPath OwfCommit.BottomParent.height_regular
  OwfCommit.BottomParent.balanced OwfCommit.BottomParent.height from OwfCommit.Recording.HeavySources.BottomParent
open private OwfCommit.SubtreeTupleLaw.uniform_caps from OwfCommit.Trees.SubtreeTupleLaw

noncomputable section

private theorem path_nil_eq {node outer : Shape} (site : AtPath node outer []) : node = outer := by
  cases site
  rfl

private theorem clock_append (a b : Jobs) : clock (a++b) = clock a + clock b := by simp [clock]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))

private abbrev A := ProtocolGrid.schedule K f
private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev fit := (ProtocolGrid.normal_iff K f n).mp normal
private abbrev grid := ProtocolGrid.thresholdAt K f n (fit K f n normal) ((A K f).copies.pair n i).1

/-- The level-dependent first and second specs in the actual selected copy. -/
abbrev widths := ThresholdParameters.widths (d n) (grid K f n normal i) (fit K f n normal)

abbrev regular (l id : ℕ) := Shape.regular (widths K f n normal i) l id

private theorem regular_output (l id : ℕ) :
    (firstSpec (regular K f n normal i l id)).outputWidth = ThresholdParameters.output n l := by
  cases l <;> rfl

private theorem outer_output : (firstSpec (layout K f n normal i)).outputWidth = F.width n :=
  ProtocolGrid.rootWidth (fit K f n normal)

private theorem regular_path_nonempty (l id : ℕ) (path : List ℕ)
    (site : AtPath (regular K f n normal i l id) (layout K f n normal i) path) : path ≠ [] := by
  intro empty
  subst path
  have eq := congrArg (fun s => (firstSpec s).outputWidth) (path_nil_eq site)
  rw [regular_output K f n normal i,outer_output K f n normal i] at eq
  have width := F.width_ge n
  have good := fit K f n normal
  have maxOut : ThresholdParameters.output n l ≤ ThresholdParameters.output n 0 := by
    unfold ThresholdParameters.output
    omega
  omega

theorem path_level (l id : ℕ) (path : List ℕ)
    (site : AtPath (regular K f n normal i l id) (layout K f n normal i) path) :
    l + path.length = ThresholdParameters.depth n + 1 := by
  have good : OwfCommit.BottomParent.balanced (layout K f n normal i) :=
    OwfCommit.BottomParent.balanced_native _ _ _ _ (Nat.zero_lt_succ _)
  have outer : OwfCommit.BottomParent.height (layout K f n normal i) = ThresholdParameters.depth n + 1 :=
    OwfCommit.BottomParent.height_native _ _ _ _ (Nat.zero_lt_succ _)
  have length := OwfCommit.BottomParent.height_atPath site good
  rw [outer,OwfCommit.BottomParent.height_regular] at length
  exact length.symm

private theorem parent_parameters (l id : ℕ) (path : List ℕ)
    (site : AtPath (regular K f n normal i (l+1) id) (layout K f n normal i) path) :
    let v := allowed K f n normal i path
    let w := ThresholdParameters.output n l
    let N := (widths K f n normal i (l+1)).1
    v ≤ 6 ∧ 37 ≤ w ∧ N.outputWidth = w-37 ∧ N.hashWidth = (v+1)*(w-1)-3 := by
  dsimp only
  have nonempty := regular_path_nonempty K f n normal i (l+1) id path site
  have plen : 0 < path.length := List.length_pos_iff.mpr nonempty
  have levels := path_level K f n normal i (l+1) id path site
  have below : l < ThresholdParameters.depth n := by omega
  have diff : ThresholdParameters.depth n - path.length = l := by omega
  have hasChild : path.isEmpty = false := by cases path <;> simp_all
  have allow : allowed K f n normal i path = ((grid K f n normal i).2.1 ⟨l,below⟩).val := by
    simp [allowed,hasChild,diff,below]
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
      (ThresholdParameters.output n l) false = _
    rw [dite_eq_left below]
    rfl

private theorem parent_ceiling (l id : ℕ) (path : List ℕ)
    (site : AtPath (regular K f n normal i (l+1) id) (layout K f n normal i) path) :
    let v := allowed K f n normal i path
    let N := (widths K f n normal i (l+1)).1
    24 + ((2 : ℝ≥0∞)^(N.outputWidth+1) / 2^N.hashWidth) *
      (∑ U ∈ (Finset.univ : Finset (Fin 7)).powersetCard v,
        ∏ _a : Fin 7, if _a ∈ U then (2 : ℝ≥0∞)^(ThresholdParameters.output n l) else 32) ≤ 32 := by
  dsimp only
  obtain ⟨free,size,out,hash⟩ := parent_parameters K f n normal i l id path site
  rw [out,hash,OwfCommit.SubtreeTupleLaw.uniform_caps]
  exact ParentBudget.internal_ceiling size free

section Native

open ParentCountingLaw

variable {C : Circuit} (D : Recording C)

private abbrev R := ExchangeGrammar.rule K f

/-- On every real starting row at a regular subtree's cut, perform its
native parent jobs in order and score the actual candidate list at its end.
The source cut has already fixed the lists. Abort contributes zero. -/
theorem mean_le (saved : Transcript → D.Memory → ℕ → Finset Message)
    (stable : ∀ t m suffix, SourceCompletion.boundary K f n normal i ≤ t.length → saved (t++suffix) m = saved t m)
    (small : ∀ t m id, (saved t m id).card ≤ 2)
    (l id : ℕ) (path : List ℕ) (prior later : Jobs)
    (partition : firstParents (layout K f n normal i) =
      prior ++ firstParents (regular K f n normal i l id) ++ later)
    (site : AtPath (regular K f n normal i l id) (layout K f n normal i) path)
    (p : Option (Row D))
    (atClock : ∀ x, p = some x → x.transcript.length = jobClock K f n normal i prior) :
    expect (freshJobs D (R K f) n (firstParents (regular K f n normal i l id))
      (jobClock K f n normal i prior) p)
      (fun o => o.elim 0 fun row => ((ParentStep.wordsAt K f D n normal i
        saved (regular K f n normal i l id) path row).card : ℝ≥0∞)) ≤ 32 := by
  induction l generalizing id path prior later p with
  | zero =>
    rw [show firstParents (regular K f n normal i 0 id) = [] from rfl,freshJobs,expect_pure]
    rcases p with _ | row
    · exact zero_le
    · change (((saved row.transcript row.memory id).filter
        (fun z => z.length = (widths K f n normal i 0).1.outputWidth)).card : ℝ≥0∞) ≤ 32
      have cap := (Finset.card_filter_le (saved row.transcript row.memory id)
        (fun z : Message => z.length = (widths K f n normal i 0).1.outputWidth)).trans
          (small row.transcript row.memory id)
      exact_mod_cast (cap.trans (by decide : 2 ≤ 32))
  | succ l ih =>
    let N := (widths K f n normal i (l+1)).1
    let N' := (widths K f n normal i (l+1)).2
    let childId := fun a : Fin 7 => id+1+a.val*subtreeSize l
    let children := fun a => regular K f n normal i l (childId a)
    let jobs := fun a => firstParents (children a)
    have parentSite : AtPath (.parent id N N' 7 children) (layout K f n normal i) path := site
    have localMean : ParentComposition.ChildMeans K f n normal i D saved
        children path prior (fun _ => 32) p := by
      intro a row reached
      let earlier := prior ++ beforeChild jobs a
      let remaining := afterChild jobs a ++ (id,N) :: later
      have split : firstParents (layout K f n normal i) = earlier ++ firstParents (children a) ++ remaining :=
        NestedTupleLaw.child_partition partition a
      have reachedClock : row.transcript.length = jobClock K f n normal i earlier := by
        obtain ⟨old,tail,was,history,_,length⟩ := freshJobs_extension D (R K f) n _ _ reached
        rw [history,List.length_append,atClock old was,length]
        simp only [earlier,jobClock,clock_append,Nat.add_assoc,jobs]
      have childAt := parentSite.childAt a
      have bound := ih (childId a) (path ++ [a.val]) earlier remaining split childAt (some row)
        (fun x was => (congrArg (fun t : Row D => t.transcript.length) (Option.some.inj was)).symm.trans reachedClock)
      simpa only [earlier,jobClock,clock_append,Nat.add_assoc,jobs] using bound
    have free : allowed K f n normal i path ≤ 7 := by
      have p := (parent_parameters K f n normal i l id path site).1
      exact p.trans (by decide : 6 ≤ 7)
    refine (ParentComposition.subtree_mean_le K f n normal i D saved
      id N N' children path prior later partition parentSite stable free (fun _ => 32) p atClock localMean).trans ?_
    have widths_eq (a : Fin 7) : (firstSpec (children a)).outputWidth = ThresholdParameters.output n l :=
      regular_output K f n normal i l (childId a)
    simpa only [ParentComposition.tupleBudget,widths_eq,N] using parent_ceiling K f n normal i l id path site

/-- The regular estimate holds uniformly for any source lists fixed before
the parent block. Each source may contribute up to two indices. -/
theorem fixed_mean_le (lists : ℕ → Finset Message) (small : ∀ id, (lists id).card ≤ 2)
    (l id : ℕ) (path : List ℕ) (prior later : Jobs)
    (partition : firstParents (layout K f n normal i) =
      prior ++ firstParents (regular K f n normal i l id) ++ later)
    (site : AtPath (regular K f n normal i l id) (layout K f n normal i) path)
    (p : Option (Row D))
    (atClock : ∀ x, p = some x → x.transcript.length = jobClock K f n normal i prior) :
    expect (freshJobs D (R K f) n (firstParents (regular K f n normal i l id))
      (jobClock K f n normal i prior) p)
      (fun o => o.elim 0 fun row => ((ParentStep.wordsAt K f D n normal i
        (fun _ _ => lists) (regular K f n normal i l id) path row).card : ℝ≥0∞)) ≤ 32 :=
  mean_le K f n normal i D (fun _ _ => lists) (fun _ _ _ _ => rfl) (fun _ _ id => small id)
    l id path prior later partition site p atClock

end Native

end
end OwfCommit.RegularCandidateMean
