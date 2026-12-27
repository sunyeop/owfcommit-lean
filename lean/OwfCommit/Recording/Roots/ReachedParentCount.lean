import OwfCommit.Binding.GuardedJobIH
import OwfCommit.Trees.ParentLabels
import OwfCommit.Binding.TriangularTwo

/-! The count at a reached parent uses the actual sliced native wire.
Its label set is determined by the earlier child jobs and source record. -/
namespace OwfCommit.ReachedParentCount

open TwoPhaseCommitment HonestOpening NativeHonestTree NativeTape.Reader NativeTreeProtocol
open InteractiveHashing NativeSenderOpening PrivateStopping TreeCandidates CausalIH
open GuardedJobIH ParentLabels
open scoped Classical ENNReal

open private OwfCommit.TreeCandidates.slices OwfCommit.TreeCandidates.slices_append
  OwfCommit.TreeCandidates.slices_take OwfCommit.TreeCandidates.slices_ids
  OwfCommit.TreeCandidates.find_id OwfCommit.TreeCandidates.shape_ids from OwfCommit.Recording.Coverage.TreeCandidates

noncomputable section

private theorem wire_earlier (layout : Shape) (reached suffix : Jobs)
    (partition : firstSources layout ++ firstParents layout = reached ++ suffix)
    (t x : Transcript) (length : t.length = clock reached) {j : ℕ} (mem : j ∈ reached.map Prod.fst) :
    nodeWire layout (t ++ x) j = nodeWire layout t j := by
  have same : OwfCommit.TreeCandidates.slices reached (t ++ x) = OwfCommit.TreeCandidates.slices reached t := by
    rw [← OwfCommit.TreeCandidates.slices_take reached (t ++ x),← length,List.take_left]
  have found : ∃ y, (OwfCommit.TreeCandidates.slices reached t).find? (fun p => p.1 == j) = some y := by
    cases hit : (OwfCommit.TreeCandidates.slices reached t).find? (fun p => p.1 == j) with
    | none =>
      rw [← OwfCommit.TreeCandidates.slices_ids reached t] at mem
      obtain ⟨p,present,rfl⟩ := List.mem_map.mp mem
      exact False.elim (by simpa using List.find?_eq_none.mp hit p present)
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,found⟩ := found
  simp only [nodeWire,partition,OwfCommit.TreeCandidates.slices_append,List.find?_append,same,found,Option.some_or]

private theorem wire_completed (layout : Shape) (reached suffix : Jobs) (id : ℕ) (N : NodeSpec)
    (partition : firstSources layout ++ firstParents layout = reached ++ (id,N) :: suffix)
    (distinct : (layout.ids).Nodup) (t : Transcript) (length : t.length = clock reached)
    (τ : PublicTranscript N.challenges N.outputWidth) :
    nodeWire layout (t ++ exchanges 0 τ) id = some (encodeFrom 0 τ) := by
  let localWire := t ++ exchanges 0 τ
  let all := firstSources layout ++ firstParents layout
  have unique : ((OwfCommit.TreeCandidates.slices all localWire).map Prod.fst).Nodup := by
    rw [OwfCommit.TreeCandidates.slices_ids]
    exact jobs_distinct layout distinct
  have target : (id,some (encodeFrom 0 τ)) ∈ OwfCommit.TreeCandidates.slices all localWire := by
    have chunk : (localWire.drop (clock reached)).take N.rounds = exchanges 0 τ := by
      rw [← length,List.drop_left]
      apply List.take_of_length_le
      exact (exchanges_length 0 τ).le
    change _ ∈ OwfCommit.TreeCandidates.slices (firstSources layout ++ firstParents layout) localWire
    rw [partition,OwfCommit.TreeCandidates.slices_append]
    apply List.mem_append_right
    rw [OwfCommit.TreeCandidates.slices,chunk,← expand_ih,compress_expand]
    exact List.mem_cons_self
  unfold nodeWire
  rw [OwfCommit.TreeCandidates.find_id _ unique target]
  rfl

private theorem candidates_earlier (H : Primitives) (outside : List ℕ → ℕ)
    (saved : ℕ → Finset Message) (a b : ℕ → Option Transcript) (layout : Shape) (path : List ℕ)
    (same : ∀ id ∈ (firstParents layout).map Prod.fst, a id = b id) :
    candidates H a outside saved layout path = candidates H b outside saved layout path := by
  induction layout generalizing path with
  | source => rfl
  | parent id N N' arity children ih =>
    have atRoot := same id (by simp [firstParents])
    have atChild (j : Fin arity) : candidates H a outside saved (children j) (path ++ [j.val]) =
        candidates H b outside saved (children j) (path ++ [j.val]) := by
      apply ih j
      intro q mem
      obtain ⟨job,here,rfl⟩ := List.mem_map.mp mem
      apply same
      apply List.mem_map.mpr
      refine ⟨job,List.mem_append_left _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,here⟩),rfl⟩
    simp only [candidates,atRoot,atChild]

private theorem expect_congr {X : Type} (μ : PMF X) (a b : X → ℝ≥0∞)
    (same : ∀ x ∈ μ.support, a x = b x) : expect μ a = expect μ b := by
  unfold expect
  apply tsum_congr
  intro x
  by_cases live : x ∈ μ.support
  · rw [same x live]
  · have dead := (PMF.apply_eq_zero_iff _ _).mpr live
    simp [dead]

/-- A shape reached by following the indicated public child ordinals. -/
inductive AtPath (node : Shape) : Shape → List ℕ → Prop where
  | here : AtPath node node []
  | child {arity : ℕ} (id : ℕ) (N N' : NodeSpec) (children : Fin arity → Shape)
      (j : Fin arity) {path : List ℕ} : AtPath node (children j) path →
        AtPath node (.parent id N N' arity children) (j.val :: path)

private theorem AtPath.parentBlock {node outer : Shape} {path : List ℕ} (atNode : AtPath node outer path) :
    ∃ a b, firstParents outer = a ++ firstParents node ++ b := by
  induction atNode with
  | here => exact ⟨[],[],by simp⟩
  | child id N N' children j h ih =>
    obtain ⟨a,b,inside⟩ := ih
    have present : firstParents (children j) ∈ List.ofFn (fun i => firstParents (children i)) :=
      List.mem_ofFn.mpr ⟨j,rfl⟩
    obtain ⟨l,r,split⟩ := List.append_of_mem present
    refine ⟨l.flatten ++ a,b ++ r.flatten ++ [(id,N)],?_⟩
    simp [firstParents,split,inside,List.append_assoc]

private theorem same_before_job {z : ℕ × NodeSpec} {a b c d : Jobs}
    (same : a ++ z :: b = c ++ z :: d) (unique : ((a ++ z :: b).map Prod.fst).Nodup) : a = c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons q c =>
      have both : ((q :: c) ++ z :: d).map Prod.fst |>.Nodup := by rw [← same]; exact unique
      have head : z = q := (List.cons.inj same).1
      subst q
      exact False.elim ((List.nodup_cons.mp both).1 (by simp))
  | cons q a ih =>
    cases c with
    | nil =>
      have head : q = z := (List.cons.inj same).1
      subst q
      exact False.elim ((List.nodup_cons.mp unique).1 (by simp))
    | cons w c =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      subst w
      exact congrArg (q :: ·) (ih tail (List.nodup_cons.mp unique).2)

private theorem earlier_children {outer : Shape} {path : List ℕ} {arity : ℕ} {id : ℕ}
    {N N' : NodeSpec} {children : Fin arity → Shape} {before after : Jobs}
    (atNode : AtPath (.parent id N N' arity children) outer path)
    (partition : firstParents outer = before ++ (id,N) :: after)
    (distinct : outer.ids.Nodup) (j : Fin arity) (q : ℕ)
    (mem : q ∈ (firstParents (children j)).map Prod.fst) : q ∈ before.map Prod.fst := by
  obtain ⟨a,b,inside⟩ := atNode.parentBlock
  let block := (List.ofFn fun k => firstParents (children k)).flatten
  have inOrder : firstParents outer = (a ++ block) ++ (id,N) :: b := by
    simpa [firstParents,block,List.append_assoc] using inside
  have unique := (jobs_distinct outer distinct)
  rw [List.map_append] at unique
  have noRepeat := unique.of_append_right
  rw [partition] at noRepeat
  have earlier : before = a ++ block := same_before_job (partition.symm.trans inOrder) noRepeat
  obtain ⟨job,inChild,rfl⟩ := List.mem_map.mp mem
  rw [earlier]
  exact List.mem_map.mpr ⟨job,List.mem_append_right _
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,inChild⟩),rfl⟩

section Reached

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))

private abbrev A := ProtocolGrid.schedule K f
private abbrev R := ExchangeGrammar.rule K f
private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev start := i.val * (A K f).copies.span n
private abbrev H := (A K f).primitives n
private abbrev outside := allowed K f n normal i
private abbrev cut := jobClock K f n normal i

private def context (t : Transcript) (m : D.Memory) := (t,m)

variable (prior later : Jobs) (id : ℕ) (N : NodeSpec)
  (choose : Predicate D (A K f) n) (active : Active (A K f) n)
  (partition : ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)

abbrev reached : PMF (Option ((Transcript × D.Memory) × Row D)) :=
  reachedPrefix K f D n normal i prior choose active (context D)

abbrev completed : PMF (Option ((Transcript × D.Memory) × (PublicTranscript N.challenges N.outputWidth × Row D))) :=
  afterJob K f D n normal i prior N (reached K f D n normal i prior choose active)

abbrev jobFromRow (q : Row D) :
    PMF (Option ((Transcript × D.Memory) × (PublicTranscript N.challenges N.outputWidth × Row D))) :=
  afterJob K f D n normal i prior N (PMF.pure (some ((q.transcript,q.memory),q)))

include partition in
/-- The physical parent appends exactly its measured job wire and carries
the same source record through both sends. -/
theorem jobFromRow_history (q : Row D) (time : q.transcript.length = cut K f n normal i prior)
    {t : Transcript} {mem : D.Memory} {τ : PublicTranscript N.challenges N.outputWidth} {p : Row D}
    (run : some ((t,mem),τ,p) ∈ (jobFromRow K f D n normal i prior N q).support) :
    t = q.transcript ∧ mem = q.memory ∧ p.transcript = t ++ exchanges 0 τ ∧ p.memory = mem := by
  let j := cut K f n normal i prior
  rw [jobFromRow,afterJob,PMF.pure_bind] at run
  change some ((t,mem),τ,p) ∈ ((ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 j (some q)).map
    (Option.map ((q.transcript,q.memory),·) ∘ readJob D N.challenges N.outputWidth 0 j)).support at run
  have law := job_wire K f D n normal i prior later id N partition q time
  dsimp only at law
  rw [← PMF.map_comp,law] at run
  let replay := fun coins => wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 j coins (wireState D q)
  let ν := (NativeIHSource.uniformRows N.outputWidth N.challenges).bind replay
  let annotate : Option (PublicTranscript N.challenges N.outputWidth × WireState C) →
      Option ((Transcript × D.Memory) × (PublicTranscript N.challenges N.outputWidth × Row D)) :=
    Option.map fun x => ((q.transcript,q.memory),x.1,putMemory D q.memory x.2)
  rw [PMF.map_comp] at run
  have run' : some ((t,mem),τ,p) ∈ (ν.map annotate).support := by
    convert run using 2
    apply congrArg (fun read => ν.map read)
    funext x
    cases x <;> rfl
  obtain ⟨out,replayed,tag⟩ := (PMF.mem_support_map_iff annotate ν _).mp run'
  rcases out with _ | ⟨τ',s⟩
  · cases tag
  change some ((q.transcript,q.memory),τ',putMemory D q.memory s) = some ((t,mem),τ,p) at tag
  cases tag
  obtain ⟨coins,_,played⟩ := (PMF.mem_support_bind_iff (NativeIHSource.uniformRows N.outputWidth N.challenges) replay _).mp replayed
  exact ⟨rfl,rfl,wireReplay_history C ((R K f).valid n) played,rfl⟩

include partition in
theorem completed_history {t : Transcript} {mem : D.Memory} {τ : PublicTranscript N.challenges N.outputWidth}
    {p : Row D} (live : some ((t,mem),τ,p) ∈ (completed K f D n normal i prior N choose active).support) :
    t.length = cut K f n normal i prior ∧ p.transcript = t ++ exchanges 0 τ := by
  change some ((t,mem),τ,p) ∈ (afterJob K f D n normal i prior N
    (reached K f D n normal i prior choose active)).support at live
  obtain ⟨before,present,run⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  rcases before with _ | ⟨h,q⟩
  · change some ((t,mem),τ,p) ∈ (PMF.pure none).support at run
    simp at run
  have time := reachedPrefix_atClock K f D n normal i prior choose active (context D) present
  have oldContext : h = (q.transcript,q.memory) := by
    change some (h,q) ∈ (reachedPrefix K f D n normal i prior choose active (context D)).support at present
    unfold reachedPrefix at present
    obtain ⟨_,_,present⟩ := (PMF.mem_support_bind_iff _ _ _).mp present
    obtain ⟨_,_,present⟩ := (PMF.mem_support_bind_iff _ _ _).mp present
    obtain ⟨oldRow,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp present
    rcases oldRow with _ | row
    · cases eq
    · cases eq
      rfl
  subst h
  have fixedRun : some ((t,mem),τ,p) ∈ (jobFromRow K f D n normal i prior N q).support := by
    simpa only [jobFromRow,afterJob,PMF.pure_bind] using run
  obtain ⟨rfl,_,history,_⟩ := jobFromRow_history K f D n normal i prior later id N partition q time fixedRun
  exact ⟨time,history⟩

variable {arity : ℕ} (N' : NodeSpec) (children : Fin arity → Shape) (path : List ℕ)
  (saved : Transcript → D.Memory → ℕ → Finset Message)

private def nativeWire (t : Transcript) : ℕ → Option Transcript :=
  nodeWire (layout K f n normal i) (t.drop (start K f n i))

private abbrev widths := fun j => (firstSpec (children j)).outputWidth

private def childLists (h : Transcript × D.Memory) : Fin arity → Finset Message :=
  fun j => candidates (H K f n) (nativeWire K f n normal i h.1) (outside K f n normal i)
    (saved h.1 h.2) (children j) (path ++ [j.val])

/-- The earlier tuples eligible for the parent label set, before its row tape is read. -/
def earlierTuples (h : Transcript × D.Memory) :=
  thresholdTuples (widths children) (outside K f n normal i path)
    (childLists K f D n normal i children path saved h)

def earlierLabels (h : Transcript × D.Memory) : Finset (Bits (N.outputWidth + N.challenges)) :=
  labelSet (widths children) N (outside K f n normal i path)
    (childLists K f D n normal i children path saved h)

theorem earlierLabelMean_le (h : Transcript × D.Memory) :
    hnorvMean (m := N.challenges) (k := N.outputWidth) (earlierLabels K f D n normal i N children path saved h) ≤
      ENNReal.ofReal (24 + (2 : ℝ)^(N.outputWidth+1) *
        (((earlierTuples K f D n normal i children path saved h).card : ℝ) / (2 : ℝ)^N.hashWidth)) :=
  hnorvMean_le (widths children) N (outside K f n normal i path)
    (childLists K f D n normal i children path saved h)

/-- Read the real list from the completed chronological transcript.
On abort the scored list is empty. -/
def reachedWords : Option ((Transcript × D.Memory) × (PublicTranscript N.challenges N.outputWidth × Row D)) → Finset Message
  | none => ∅
  | some (h,_,p) => candidates (H K f n) (nativeWire K f n normal i p.transcript) (outside K f n normal i)
      (saved h.1 h.2) (.parent id N N' arity children) path

include partition in
/-- The completed native slice gives exactly the compatible words for the
labels determined by the earlier transcript and source record. -/
theorem compatible_of_history
    (atNode : AtPath (.parent id N N' arity children) (layout K f n normal i) path)
    {t : Transcript} {mem : D.Memory} {τ : PublicTranscript N.challenges N.outputWidth} {p : Row D}
    (length : t.length = cut K f n normal i prior) (chronological : p.transcript = t ++ exchanges 0 τ) :
    ((reachedWords K f D n normal i id N N' children path saved (some ((t,mem),τ,p))).card : ℝ≥0∞) =
      meanReward (earlierLabels K f D n normal i N children path saved (t,mem)) τ := by
  have earlier := earlier_children atNode partition (OwfCommit.TreeCandidates.shape_ids K f n normal i)
  let allEarlier := firstSources (layout K f n normal i) ++ prior
  have length' : (t.drop (start K f n i)).length = clock allEarlier := by
    rw [List.length_drop,length]
    change start K f n i + clock (firstSources (layout K f n normal i)) + clock prior - start K f n i = _
    simp [allEarlier,clock,Nat.add_assoc]
  have drop : p.transcript.drop (start K f n i) = t.drop (start K f n i) ++ exchanges 0 τ := by
    rw [chronological,List.drop_append,Nat.sub_eq_zero_of_le, List.drop_zero]
    rw [length]
    change start K f n i ≤ start K f n i + clock (firstSources (layout K f n normal i)) + clock prior
    omega
  have jobs : firstSources (layout K f n normal i) ++ firstParents (layout K f n normal i) =
      allEarlier ++ (id,N) :: later := by
    change firstParents (layout K f n normal i) = _ at partition
    simp [allEarlier,partition,List.append_assoc]
  have current : nativeWire K f n normal i p.transcript id = some (encodeFrom 0 τ) := by
    unfold nativeWire
    rw [drop]
    exact wire_completed _ _ _ _ _ jobs (OwfCommit.TreeCandidates.shape_ids K f n normal i) _ length' τ
  have stable (j : Fin arity) : candidates (H K f n) (nativeWire K f n normal i p.transcript)
      (outside K f n normal i) (saved t mem) (children j) (path ++ [j.val]) =
        childLists K f D n normal i children path saved (t,mem) j := by
    apply candidates_earlier
    intro q mem
    unfold nativeWire
    rw [drop]
    exact wire_earlier _ _ _ jobs _ _ length' (by simpa [allEarlier] using Or.inr (earlier j q mem))
  have hash : NodePrimitives (H K f n) := by
    let h := (ProtocolGrid.normal_iff K f n).mp normal
    exact ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
      (fun _ H _ _ _ _ _ _ => NodePrimitives H) (fun _ => NativeTreeProtocol.nodePrimitives _ _ _)
  rw [reachedWords,parent_card _ _ _ _ _ _ _ _ _ hash τ current]
  change ((compatibleCount (labelSet (widths children) N (outside K f n normal i path)
    (fun j => candidates (H K f n) (nativeWire K f n normal i p.transcript) (outside K f n normal i)
      (saved t mem) (children j) (path ++ [j.val]))) τ : ℕ) : ℝ≥0∞) = _
  rw [funext stable]
  rfl

include partition in
/-- The actual reached native count, including abort with zero contribution.
The input expectation uses exactly the earlier child lists and saved record. -/
theorem mean_le (atNode : AtPath (.parent id N N' arity children) (layout K f n normal i) path) :
    expect (completed K f D n normal i prior N choose active)
      (fun x => ((reachedWords K f D n normal i id N N' children path saved x).card : ℝ≥0∞)) ≤
    expect (reached K f D n normal i prior choose active) (fun x => x.elim 0 fun h =>
      ENNReal.ofReal (24 + (2 : ℝ)^(N.outputWidth+1) *
        (((earlierTuples K f D n normal i children path saved h.1).card : ℝ) / (2 : ℝ)^N.hashWidth))) := by
  let Γ := earlierLabels K f D n normal i N children path saved
  have compare (x) (live : x ∈ (completed K f D n normal i prior N choose active).support) :
      ((reachedWords K f D n normal i id N N' children path saved x).card : ℝ≥0∞) =
        prefixScore (fun h => meanReward (Γ h)) x := by
    rcases x with _ | ⟨⟨t,mem⟩,τ,p⟩
    · simp [reachedWords,prefixScore]
    obtain ⟨length,history⟩ := completed_history K f D n normal i prior later id N choose active partition live
    exact compatible_of_history K f D n normal i prior later id N partition N' children path saved atNode length history
  rw [expect_congr _ _ (prefixScore (fun h => meanReward (Γ h))) compare]
  have bound := reached_hnorv_bounds K f D n normal i prior later id N choose active (context D) partition Γ 52
    (TriangularTwo.fixedSet N.challenges N.outputWidth)
  apply bound.1.trans
  apply expect_mono
  rintro (_ | ⟨h,p⟩)
  · exact le_rfl
  · exact earlierLabelMean_le K f D n normal i N children path saved h

end Reached

end
end OwfCommit.ReachedParentCount
