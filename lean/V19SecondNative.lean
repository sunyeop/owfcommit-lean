import V19SecondPlan
import V19SelectedRootRead
import V19SecondRootLaw

/-! The canonical second plan reads the actual native postorder execution. -/
namespace OwfCommit.V19SecondNative

open InteractiveHashing InterleavedHiding NativeHonestTree NativeSubtreeHiding
open V19Parameters V19OpenedRecursion
open V19PlannedNative (PaddedSources doneValue)
open scoped Classical

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] V19OpenedRecursion.Tape V19SecondPlan.secondSpec

def seedRead (S : NodeSpec) (p : NodeTape) : Bits S.seedWidth :=
  if h : p.spec.seedWidth = S.seedWidth then h ▸ p.seed else fun _ => false

@[simp] theorem seedRead_self (S : NodeSpec) (g : Bits S.seedWidth) : seedRead S ⟨S,g⟩ = g := by
  simp [seedRead]

def secondSeed (S : NodeSpec) : TwoPhaseTape → Bits S.seedWidth
  | .source _ _ _ q => seedRead S q
  | .parent _ _ q _ _ => seedRead S q

variable {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
  (roots : ℕ) (normal : output n 0 < n)

abbrev spec := V19SecondPlan.secondSpec A roots normal

def fallback : (l : ℕ) → Tape A roots normal l
  | 0 => (fun _ => false, fun _ => false)
  | l+1 => (fun _ => fallback l, fun _ => false)

/-- Decode the actual original preimage at each leaf and the second seed
at each node. Off-shape defaults are used only to make the reader total. -/
def read : (l : ℕ) → TwoPhaseTape → Tape A roots normal l
  | 0, t => (V19MembershipTape.sourceInput n t, secondSeed (spec A roots normal 0) t)
  | l+1, t => (V19MembershipTape.children 7 (fallback A roots normal l) (read l) t,
    secondSeed (spec A roots normal (l+1)) t)

theorem read_source_padded (id : ℕ) (x : Bits n) (p : NodeTape) (g : Bits (spec A roots normal 0).seedWidth) :
    read A roots normal 0 (.source id (pad (inputWidth n d) x) p ⟨spec A roots normal 0,g⟩) = (x,g) := by
  simp [read, secondSeed, V19MembershipTape.sourceInput_pad]

theorem read_parent_seeds (l id : ℕ) (p : NodeTape) (g : Bits (spec A roots normal (l+1)).seedWidth)
    (child : Fin 7 → TwoPhaseTape) :
    read A roots normal (l+1) (.parent id p ⟨spec A roots normal (l+1),g⟩ 7 child) =
      (fun i => read A roots normal l (child i),g) := by
  simp [read, secondSeed, V19MembershipTape.children]

def rootChildren (t : TwoPhaseTape) : Fin roots → Tape A roots normal (depth n) :=
  V19MembershipTape.children roots (fallback A roots normal (depth n)) (read A roots normal (depth n)) t

theorem rootChildren_parent (id : ℕ) (p q : NodeTape) (child : Fin roots → TwoPhaseTape) :
    rootChildren A roots normal (.parent id p q roots child) = (fun i => read A roots normal (depth n) (child i)) := by
  simp [rootChildren, V19MembershipTape.children]

def rootSeed (positive : 0 < roots) (t : TwoPhaseTape) : Bits (V19RootReplay.phaseSpec positive A true).seedWidth :=
  secondSeed (V19RootReplay.phaseSpec positive A true) t

@[simp] theorem rootSeed_parent (positive : 0 < roots) (id : ℕ) (p : NodeTape)
    (g : Bits (V19RootReplay.phaseSpec positive A true).seedWidth) (child : Fin roots → TwoPhaseTape) :
    rootSeed A roots positive (.parent id p ⟨V19RootReplay.phaseSpec positive A true,g⟩ roots child) = g := by
  simp [rootSeed, secondSeed]

/- Keep the same jobs when viewing their postorder through the sources-first projection API. -/
private def postTree : Tree → Tree
  | .leaf j => .parent j 0 Fin.elim0
  | .parent j a kids => .parent j a (fun i => postTree (kids i))

@[simp] private theorem postTree_id (t : Tree) : (postTree t).id = t.id := by cases t <;> rfl

@[simp] private theorem postTree_root (t : Tree) : (postTree t).rootJob = t.rootJob := by cases t <;> rfl

private theorem empty_flatten {I : Type} {a : ℕ} (words : Fin a → List I) (empty : ∀ i, words i = []) :
    (List.ofFn words).flatten = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  obtain ⟨block,h,which⟩ := List.mem_flatten.mp mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  simp [empty i] at which

@[simp] private theorem postTree_sources (t : Tree) : (postTree t).sources = [] := by
  induction t with
  | leaf => rfl
  | parent j a kids ih => exact empty_flatten _ ih

@[simp] private theorem postTree_parents (t : Tree) : (postTree t).parents = t.postorder := by
  induction t with
  | leaf => rfl
  | parent j a kids ih => simp [postTree, Tree.parents, Tree.postorder, ih]

@[simp] private theorem postTree_order (t : Tree) : (postTree t).firstOrder = t.postorder := by
  simp [Tree.firstOrder]

private theorem postTree_join {a : ℕ} (id : ℕ) (S : NodeSpec) (g : Bits S.seedWidth) (ch : Fin a → Tree) :
    postTree (Tree.join id S g a ch) = Tree.join id S g a (fun i => postTree (ch i)) := by
  simp [postTree, Tree.join]

/-- The completed optional index read from the actual second-phase job log. -/
def nativeIndex (width : ℕ) (t : Tree) (wire : Transcript) : Option (Bits width) :=
  V19NativeParentRead.nativeIndex t width t.postorder wire

private theorem postTree_index (width : ℕ) (t : Tree) (wire : Transcript) :
    V19PlannedNative.nativeIndex width (postTree t) wire = nativeIndex width t wire := by
  rw [V19PlannedNative.nativeIndex, nativeIndex, V19NativeParentRead.completion_index,
    V19NativeParentRead.completion_index, postTree_order, postTree_id]

private def refs : Input → List ℕ
  | .source _ => []
  | .children keys => keys

private theorem root_post (t : Tree) : t.rootJob ∈ t.postorder := by
  cases t <;> simp [Tree.rootJob,Tree.postorder]

private theorem second_refs (t : TwoPhaseTape) (j : Job) (mem : j ∈ t.secondTree.postorder)
    (key : ℕ) (ref : key ∈ refs j.input) : ∃ sought ∈ t.secondTree.postorder, sought.id = key := by
  induction t generalizing j key with
  | source id x p q =>
    simp [TwoPhaseTape.secondTree, Tree.postorder] at mem
    subst j
    simp [refs] at ref
  | parent id p q a kids ih =>
    let ch := fun i => (kids i).secondTree
    let parent := Job.parent id q.spec (List.ofFn fun i => (ch i).id) q.seed
    change j ∈ (List.ofFn fun i => (ch i).postorder).flatten ++ [parent] at mem
    change ∃ sought ∈ (List.ofFn fun i => (ch i).postorder).flatten ++ [parent], sought.id = key
    rcases List.mem_append.mp mem with prior | last
    · obtain ⟨block,belongs,member⟩ := List.mem_flatten.mp prior
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp belongs
      obtain ⟨s,inside,eq⟩ := ih i j member key ref
      exact ⟨s,List.mem_append_left _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,inside⟩),eq⟩
    · have same : j = parent := List.mem_singleton.mp last
      subst j
      change key ∈ List.ofFn (fun i => (ch i).id) at ref
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ref
      exact ⟨(ch i).rootJob,List.mem_append_left _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,root_post (ch i)⟩), V19NativeParentRead.rootJob_id _⟩

private theorem tags_postTree {arity : ℕ} (ch : Fin arity → Tree) :
    V19PlannedVisits.taggedJobs (fun i => postTree (ch i)) = V19SecondPlan.taggedPostorder ch := by
  simp only [V19PlannedVisits.taggedJobs, postTree_sources, List.map_nil, postTree_parents, V19SecondPlan.taggedPostorder]
  rw [empty_flatten _ (fun _ => rfl), List.nil_append]

private theorem tags_jobs {arity : ℕ} (ch : Fin arity → Tree) :
    (V19PlannedVisits.taggedJobs ch).map Prod.snd = V19NativeParentRead.childJobs ch := by
  simp [V19PlannedVisits.taggedJobs, V19NativeParentRead.childJobs, List.map_flatten, List.map_ofFn, Function.comp_def]

private theorem post_projection {arity : ℕ} (positive : 0 < arity) (child : Fin arity → TwoPhaseTape)
    (keys : ((V19NativeParentRead.childJobs (fun i => postTree (child i).secondTree)).map Job.id).Nodup) :
    let ch := fun i => postTree (child i).secondTree
    let jobs := V19NativeParentRead.childJobs ch
    ∃ owner : ℕ → Fin arity,
      V19SubtreeWire.visits owner jobs = V19SecondPlan.taggedVisits (fun i => (child i).secondTree) ∧
      (∀ i, localJobs owner i jobs = (ch i).firstOrder) ∧ ∀ j ∈ jobs, localInput owner j := by
  dsimp only
  let ch := fun i => postTree (child i).secondTree
  let tags := V19PlannedVisits.taggedJobs ch
  have tagKeys : (tags.map (fun v => v.2.id)).Nodup := by
    have h := keys
    change ((V19NativeParentRead.childJobs ch).map Job.id).Nodup at h
    rw [← tags_jobs ch, List.map_map] at h
    exact h
  obtain ⟨owner,fit⟩ := V19PlannedVisits.owner_exists ⟨0,positive⟩ tags tagKeys
  have order := V19PlannedVisits.visits_tagged_owner ch owner fit
  have projection := V19PlannedVisits.local_tagged_owner ch owner fit
  rw [tags_jobs] at order
  simp only [tags_jobs] at projection
  refine ⟨owner,order.trans ?_,projection,?_⟩
  · unfold V19PlannedVisits.taggedVisits V19SecondPlan.taggedVisits
    exact congrArg (fun ts => visitSchedule (ts.map fun v => (v.1,v.2.spec))) (tags_postTree _)
  · intro j mem
    change j ∈ V19NativeParentRead.childJobs ch at mem
    rw [← tags_jobs] at mem
    obtain ⟨⟨i,w⟩,there,rfl⟩ := List.mem_map.mp mem
    have here : w ∈ (child i).secondTree.postorder := by
      simpa only [ch, postTree_order] using (V19PlannedVisits.mem_tagged ch i w).mp there
    have references (key : ℕ) (h : key ∈ refs w.input) : owner key = owner w.id := by
      obtain ⟨s,member,id⟩ := second_refs (child i) w here key h
      have tagged : (i,s) ∈ tags := (V19PlannedVisits.mem_tagged ch i s).mpr (by simpa [ch] using member)
      exact (id ▸ fit (i,s) tagged).trans (fit (i,w) there).symm
    change localInput owner w
    cases src : w.input
    · simp [localInput, src]
    · simp only [localInput, src]
      intro key h
      exact references key (by simpa [refs,src] using h)

open V19NativeParentRead (childJobs childIndices)
open V19RootWireLaw (childrenWire rootWire rootRead)

private def secondOf : Shape → NodeSpec
  | .source _ _ q => q
  | .parent _ _ q _ _ => q

private theorem secondOf_regular (w : ℕ → NodeSpec × NodeSpec) (l id : ℕ) :
    secondOf (Shape.regular w l id) = (w l).2 := by cases l <;> rfl

private theorem secondSpec_tree (t : TwoPhaseTape) :
    t.secondTree.rootJob.spec = secondOf (NativeTape.Reader.shapeOf t) := by cases t <;> rfl

private def arityOf : Shape → ℕ
  | .source .. => 0
  | .parent _ _ _ a _ => a

private def childrenOf (a : ℕ) : Shape → Option (Fin a → Shape)
  | .source .. => none
  | .parent _ _ _ b kids => if h : a = b then some (fun i => kids (Fin.cast h i)) else none

private theorem secondTree_ids (t : TwoPhaseTape) : t.secondTree.preorderIds = (NativeTape.Reader.shapeOf t).ids := by
  induction t with
  | source => rfl
  | parent id p q ar ch ih =>
    simp only [TwoPhaseTape.secondTree, Tree.join, Tree.preorderIds, NativeTape.Reader.shapeOf,
      Shape.ids, Job.parent, ih]

private theorem postorder_ids {t : TwoPhaseTape} (keys : (NativeTape.Reader.shapeOf t).ids.Nodup) :
    (t.secondTree.postorder.map Job.id).Nodup := by
  rw [(t.secondTree.postorder_perm_ids).nodup_iff, secondTree_ids]
  exact keys

private theorem parent_read {arity width bound l : ℕ} {X : Type}
    {s : Fin arity → Protocol X (Bits width) (WireWord bound)} (visits : Scheduled s)
    (follows : V19PlannedVisits.follows visits (V19SecondPlan.order A roots normal arity l))
    (positive : 0 < arity) (valid : l ≤ depth n) (id : ℕ) (R : NodeSpec) (g : Bits R.seedWidth)
    (fit : arity*width = R.inputWidth) (children : Fin arity → TwoPhaseTape) (offset : Fin arity → ℕ)
    (typed : ∀ i, NativeTape.Reader.shapeOf (children i) =
      Shape.regular (widths d (selected A roots) normal) l (offset i))
    (widths_eq : ∀ i, (children i).secondTree.rootJob.spec.outputWidth = width)
    (distinct : ((Tree.join id R g arity (fun i => (children i).secondTree)).postorder.map Job.id).Nodup)
    (x : Fin arity → X) (w : Transcript)
    (full : w.length = rounds (Tree.join id R g arity (fun i => (children i).secondTree)).postorder)
    (agree : ∀ i wire, wire.length = rounds (children i).secondTree.postorder →
      doneValue (V19NodeProtocol.observe (x i) (s i) (V19NodeProtocol.flattenWire wire)) =
        nativeIndex width (children i).secondTree wire) :
    (V19ScheduleRead.read visits x (childrenWire R w)).bind
      (fun z => rootRead R (V19NativeParentRead.packCast fit z) g (rootWire R w)) =
        nativeIndex R.outputWidth (Tree.join id R g arity (fun i => (children i).secondTree)) w := by
  let orig := fun i => (children i).secondTree
  let ch := fun i => postTree (orig i)
  let root := Tree.join id R g arity orig
  let jobs := childJobs ch
  let todo := V19SecondPlan.order A roots normal arity l
  let p := childrenWire R w
  have adapted : (Tree.join id R g arity ch).firstOrder = root.postorder := by
    change (Tree.join id R g arity ch).firstOrder = (Tree.join id R g arity orig).postorder
    rw [← postTree_order (Tree.join id R g arity orig), postTree_join]
  have nativeOrder := V19NativeParentRead.firstOrder_join id R g ch
  change (root.postorder.map Job.id).Nodup at distinct
  rw [← adapted, nativeOrder, List.map_append] at distinct
  have keys : (jobs.map Job.id).Nodup := distinct.of_append_left
  have fresh : id ∉ jobs.map Job.id := by
    intro inJobs
    exact (List.nodup_append.mp distinct).2.2 id inJobs id (by simp [Job.parent]) rfl
  obtain ⟨owner,ord,origin,closed⟩ := post_projection positive children keys
  have visitEq : V19SubtreeWire.visits owner jobs = todo :=
    ord.trans (V19SecondPlan.native_tagged_order A roots normal children offset valid typed)
  have pLen : p.length = rounds jobs := by
    have total : w.length = rounds jobs + R.rounds := by
      change w.length = rounds root.postorder at full
      rw [← adapted, nativeOrder] at full
      simpa [rounds, jobs, Job.parent] using full
    unfold p childrenWire
    rw [List.length_take, total, Nat.add_sub_cancel]
    exact min_eq_left (Nat.le_add_right _ _)
  have len : p.length = todo.length := by rw [pLen, ← visitEq, V19SubtreeWire.visits_length]
  have point (i : Fin arity) : doneValue (V19NodeProtocol.observe (x i) (s i)
      (V19NodeProtocol.flattenWire (V19SubtreeWire.history i todo p))) =
        V19PlannedNative.nativeIndex width (ch i) (V19SubtreeWire.history i todo p) := by
    have elapsed := V19PlannedNative.history_length i todo p len
    rw [V19SecondPlan.order_count A roots normal arity l i,
      ← V19SecondPlan.native_rounds A roots normal l _ valid (children i) (typed i)] at elapsed
    exact (agree i _ elapsed).trans (postTree_index width (orig i) _).symm
  have readEq := V19PlannedNative.read_children visits todo follows ch owner x p len visitEq closed origin point
  have rootEq := V19NativeParentRead.joinIndex id R g ch width fit keys fresh (fun i => by simpa [ch,orig] using widths_eq i) w
  change (V19ScheduleRead.read visits x p).bind _ = _
  rw [readEq, Option.bind_assoc]
  refine rootEq.symm.trans ?_
  change V19PlannedNative.nativeIndex R.outputWidth (Tree.join id R g arity ch) w = nativeIndex R.outputWidth root w
  have eq : Tree.join id R g arity ch = postTree root := (postTree_join id R g orig).symm
  rw [eq, postTree_index]

private theorem source_observe (bound id : ℕ) (fit : 7*(spec A roots normal 0).inputWidth ≤ bound)
    (x : Bits n) (p : NodeTape) (g : Bits (spec A roots normal 0).seedWidth)
    (w : Transcript) (full : w.length = (spec A roots normal 0).rounds) :
    let t := TwoPhaseTape.source id (pad (inputWidth n d) x) p ⟨spec A roots normal 0,g⟩
    doneValue (V19NodeProtocol.observe (read A roots normal 0 t)
      (V19SecondPlan.levelPlan A roots normal bound 0 (Nat.zero_le _)).protocol (V19NodeProtocol.flattenWire w)) =
      nativeIndex (output n 0) t.secondTree w := by
  dsimp only
  rw [read_source_padded]
  change doneValue (V19NodeProtocol.observe (x,g) (V19SourceProtocol.protocol A roots normal true bound)
    (V19NodeProtocol.flattenWire w)) = _
  refine (congrArg doneValue (V19SourceProtocol.observe_source A roots normal true fit x g w)).trans ?_
  let S := spec A roots normal 0
  let value := V19SourceProtocol.inputRead A roots normal true x
  let word := pad (inputWidth n d) x
  let j : Job := ⟨id,S,.source word,g⟩
  change doneValue (V19NodeProtocol.readProgress (S.label value g) (S.localRun value g w)) =
    nativeIndex (output n 0) (.leaf j) w
  have decoded : decodeBits S.inputWidth word = some value := V19SourceProtocol.decode_source_word A roots normal true x
  have take : w.take S.rounds = w := List.take_of_length_le full.le
  have drop : w.drop S.rounds = [] := List.drop_of_length_le full.le
  unfold nativeIndex V19NativeParentRead.nativeIndex Tree.completedRoot completion
  cases localRun : S.localRun value g w with
  | abort => simp [doneValue, V19NodeProtocol.readProgress, Tree.postorder, run, Input.read, j, decoded, take, localRun]; rfl
  | send msg => simp [doneValue, V19NodeProtocol.readProgress, Tree.postorder, run, Input.read, j, decoded, take, localRun]; rfl
  | complete t =>
    simp [doneValue, V19NodeProtocol.readProgress, Tree.postorder, run, Input.read, j, decoded, take, drop, localRun,
      Tree.id, NodeSpec.record]
    exact (decodeBits_ofFn _).symm

/-- At each selected regular depth, the planned second protocol and the actual
native postorder sender give the same optional index on a full wire. -/
theorem level_observe (l id : ℕ) (valid : l ≤ depth n) (t : TwoPhaseTape)
    (typed : NativeTape.Reader.shapeOf t = Shape.regular (widths d (selected A roots) normal) l id)
    (padded : PaddedSources n d t) (w : Transcript) (full : w.length = rounds t.secondTree.postorder) :
    doneValue (V19NodeProtocol.observe (read A roots normal l t)
      (V19SecondPlan.levelPlan A roots normal (V19SecondPlan.alphabet n roots d) l valid).protocol
      (V19NodeProtocol.flattenWire w)) = nativeIndex (output n l) t.secondTree w := by
  induction l generalizing id t w with
  | zero =>
    cases t with
    | parent => simp [NativeTape.Reader.shapeOf, Shape.regular] at typed
    | source key word p q =>
      cases q with
      | mk S g =>
        have specs : S = spec A roots normal 0 := congrArg secondOf typed
        subst S
        obtain ⟨x,rfl⟩ := padded
        have elapsed : w.length = (spec A roots normal 0).rounds := by
          simpa [TwoPhaseTape.secondTree, Tree.postorder, rounds] using full
        exact source_observe A roots normal _ key (V19SecondPlan.alphabet_fits A roots normal 0) x p g w elapsed
  | succ l ih =>
    cases t with
    | source => simp [NativeTape.Reader.shapeOf, Shape.regular] at typed
    | parent key p q a child =>
      have ar : a = 7 := congrArg arityOf typed
      subst a
      cases q with
      | mk S g =>
        have specs : S = spec A roots normal (l+1) :=
          ((congrArg secondOf typed).trans (secondOf_regular _ _ _)).trans (V19SecondPlan.secondSpec_selected A roots normal (l+1) valid)
        subst S
        let R := spec A roots normal (l+1)
        let parent := TwoPhaseTape.parent key p ⟨R,g⟩ 7 child
        let ch := fun i => (child i).secondTree
        let validChild : l ≤ depth n := Nat.le_of_lt valid
        let bound := V19SecondPlan.alphabet n roots d
        let plan := V19SecondPlan.childAssembly A roots normal bound l validChild
        let todo := V19SecondPlan.order A roots normal 7 l
        let x := fun i => read A roots normal l (child i)
        let pre := childrenWire R w
        let suff := rootWire R w
        let offset := fun i : Fin 7 => id+1+i.val*subtreeSize l
        have eqKids := congrArg (childrenOf 7) typed
        simp only [NativeTape.Reader.shapeOf, Shape.regular, childrenOf, dite_true, Fin.cast_refl, Option.some.injEq] at eqKids
        have childShape (i : Fin 7) : NativeTape.Reader.shapeOf (child i) = Shape.regular
            (widths d (selected A roots) normal) l (offset i) := congrFun eqKids i
        have width_eq (i : Fin 7) : (ch i).rootJob.spec.outputWidth = output n l := by
          change (child i).secondTree.rootJob.spec.outputWidth = _
          rw [secondSpec_tree, childShape i, secondOf_regular]
          exact congrArg Prod.snd (width_output (d := d) (selected A roots) normal l)
        have distinct : ((Tree.join key R g 7 ch).postorder.map Job.id).Nodup :=
          postorder_ids (t := parent) (by rw [show NativeTape.Reader.shapeOf parent = _ from typed]; exact Shape.regular_ids_nodup _ _ _)
        have total : w.length = 7 * V19SecondPlan.roundsAt A roots normal l + R.rounds := by
          change w.length = rounds parent.secondTree.postorder at full
          rw [V19SecondPlan.native_rounds A roots normal (l+1) id valid parent typed] at full
          exact full
        have preLen : pre.length = todo.length := by
          unfold pre childrenWire todo
          rw [V19SecondPlan.order_length, List.length_take, total, Nat.add_sub_cancel]
          exact min_eq_left (Nat.le_add_right _ _)
        have readLaw := parent_read A roots normal plan.1 plan.2 (by decide : 0 < 7) validChild key R g rfl
          child offset childShape width_eq distinct x w full
          (fun i wire elapsed => ih _ validChild (child i) (childShape i) (padded i) wire elapsed)
        have wire := List.take_append_drop (w.length - R.rounds) w
        rw [V19SecondPlan.levelPlan_succ_protocol, read_parent_seeds]
        change doneValue (V19NodeProtocol.observe (x,g) (V19SubtreeStep.compose R NativeTargetHash.pack plan.1)
          (V19NodeProtocol.flattenWire w)) = nativeIndex R.outputWidth (Tree.join key R g 7 ch) w
        conv_lhs => rw [← wire]
        erw [V19PlannedRead.observe_compose R NativeTargetHash.pack (V19SecondPlan.alphabet_fits A roots normal (l+1))
          plan.1 todo plan.2 (x,g) pre suff preLen]
        erw [← readLaw]
        cases result : V19ScheduleRead.read plan.1 x pre with
        | none => rfl
        | some y =>
          change doneValue (V19NodeProtocol.readProgress (R.label (NativeTargetHash.pack y) g)
            (R.localRun (NativeTargetHash.pack y) g suff)) = rootRead R (NativeTargetHash.pack y) g suff
          unfold rootRead
          cases R.localRun (NativeTargetHash.pack y) g suff <;> rfl

section Selected

open V19RecursiveTape (SenderTape rootCount)

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
  (family : FunctionFamily D) {m : ℕ} (h : output m 0 < m) (B : TreeThresholds (family m) (depth m))

private abbrev N := rootCount K family (n := m)
private abbrev positiveN : 0 < N K family (m := m) := Nat.zero_lt_succ _
private abbrev phaseRoot := V19RootReplay.phaseSpec (positiveN K family (m := m)) B true
private abbrev selectedShape := tree (D m) (selected B (N K family (m := m))) h (positiveN K family)

theorem rounds_of_shape (t : TwoPhaseTape)
    (typed : NativeTape.Reader.shapeOf t = selectedShape K family h B) :
    (V19Grid.schedule K family).secondRounds m = rounds t.secondTree.postorder := by
  rw [V19Grid.secondRounds_selected K family m h (selected B (N K family (m := m))),
    NativeTreeProtocol.clock_jobs, NativeTape.Reader.secondMetadata, typed]
  rfl

/-- The schedule's public second clock is exactly the actual native postorder clock. -/
theorem selected_rounds (s : SenderTape K family (n := m)) :
    (V19Grid.schedule K family).secondRounds m =
      rounds (V19MembershipTape.nativeTape K family h B s).secondTree.postorder :=
  rounds_of_shape K family h B _ (V19PlannedVisits.nativeTape_shape K family h B s)

private def shapeId : Shape → ℕ
  | .source id .. => id
  | .parent id .. => id

theorem root_data_of_shape (t : TwoPhaseTape) (typed : NativeTape.Reader.shapeOf t = selectedShape K family h B)
    (padded : PaddedSources m (D m) t) :
    ∃ (p : NodeTape) (ch : Fin (N K family (m := m)) → TwoPhaseTape),
      t = .parent 0 p ⟨phaseRoot K family B,rootSeed B (N K family (m := m)) (positiveN K family) t⟩ _ ch ∧
      ∀ i, NativeTape.Reader.shapeOf (ch i) =
        Shape.regular (widths (D m) (selected B (N K family (m := m))) h) (depth m) (1 + i.val * subtreeSize (depth m)) ∧
        PaddedSources m (D m) (ch i) := by
  cases t with
  | source => simp [NativeTape.Reader.shapeOf, selectedShape, tree, Shape.v19] at typed
  | parent id p q ar ch =>
    have arity : ar = N K family (m := m) := congrArg arityOf typed
    have key : id = 0 := congrArg shapeId typed
    subst ar id
    cases q with
    | mk S g =>
      have specEq : S = phaseRoot K family B :=
        (congrArg secondOf typed).trans (V19RootReplay.phaseSpec_eq (positiveN K family (m := m)) B true).symm
      subst S
      have kids := congrArg (childrenOf (N K family (m := m))) typed
      simp only [NativeTape.Reader.shapeOf, selectedShape, tree, Shape.v19, childrenOf, dite_true, Fin.cast_refl,
        Option.some.injEq] at kids
      exact ⟨p,ch,by rw [rootSeed_parent],fun i => ⟨congrFun kids i,padded i⟩⟩

/-- The actual selected tape has the public second root spec and uses exactly
the second seed returned by `rootSeed`. Its children retain their native shapes. -/
theorem selected_root_data (s : SenderTape K family (n := m)) :
    let t := V19MembershipTape.nativeTape K family h B s
    ∃ (p : NodeTape) (ch : Fin (N K family (m := m)) → TwoPhaseTape),
      t = .parent 0 p ⟨phaseRoot K family B,rootSeed B (N K family (m := m)) (positiveN K family) t⟩ _ ch ∧
      ∀ i, NativeTape.Reader.shapeOf (ch i) =
        Shape.regular (widths (D m) (selected B (N K family (m := m))) h) (depth m) (1 + i.val * subtreeSize (depth m)) ∧
        PaddedSources m (D m) (ch i) := by
  dsimp only
  obtain ⟨q,ch,same,cert⟩ := V19SelectedData.root_data K family h B s
  cases q with
  | mk S g =>
    have shape := V19PlannedVisits.nativeTape_shape K family h B s
    rw [same] at shape
    have specEq : S = phaseRoot K family B := by
      have e := congrArg secondOf shape
      have wanted := V19RootReplay.phaseSpec_eq (positiveN K family (m := m)) B true
      exact e.trans wanted.symm
    subst S
    refine ⟨⟨V19RootReplay.phaseSpec (positiveN K family) B false,V19RecursiveTape.rootSeed K family h B s⟩,ch,?_,cert⟩
    rw [same, rootSeed_parent]

private theorem done_cast {X : Type} {bound a b : ℕ}
    (e : a = b) (P : Protocol X (Bits a) (WireWord bound)) (x : X) (w : Transcript) :
    doneValue (V19NodeProtocol.observe x (e ▸ P : Protocol X (Bits b) (WireWord bound))
      (V19NodeProtocol.flattenWire w)) =
      (doneValue (V19NodeProtocol.observe x P (V19NodeProtocol.flattenWire w))).map
        (fun v : Bits a => (e ▸ v : Bits b)) := by
  subst b
  cases doneValue (V19NodeProtocol.observe x P (V19NodeProtocol.flattenWire w)) <;> rfl

private theorem index_cast {a b : ℕ} (e : a = b) (t : Tree) (w : Transcript) :
    (nativeIndex a t w).map (fun v : Bits a => (e ▸ v : Bits b)) = nativeIndex b t w := by
  subst b
  cases nativeIndex a t w <;> rfl

/-- Every full wire gives the same optional index in the canonical continuation
and the native postorder run on any padded tape of the selected shape. -/
theorem read_eq_full_of_shape (openings : Fin (N K family (m := m)) → Opening B (N K family (m := m)) h (depth m))
    (t : TwoPhaseTape) (typed : NativeTape.Reader.shapeOf t = selectedShape K family h B)
    (padded : PaddedSources m (D m) t) (w : Transcript)
    (full : w.length = (V19Grid.schedule K family).secondRounds m) :
    V19SecondRootLaw.secondRead B (V19SecondPlan.rootSchedule B h ((V19Grid.schedule K family).inputPred m) openings)
      (rootChildren B (N K family (m := m)) h t) (rootSeed B (N K family (m := m)) (positiveN K family) t) w =
        nativeIndex (N K family (m := m)) t.secondTree w := by
  let count := N K family (m := m)
  let R := phaseRoot K family B
  let g := rootSeed B count (positiveN K family) t
  let parentPlan := V19SecondPlan.rootSchedule B h ((V19Grid.schedule K family).inputPred m) openings
  obtain ⟨p,children,tree,cert⟩ := root_data_of_shape K family h B t typed padded
  let ch := fun i => (children i).secondTree
  let x := fun i => read B count h (depth m) (children i)
  have treeEq : t.secondTree = Tree.join 0 R g count ch := by
    exact congrArg TwoPhaseTape.secondTree tree
  have childEq : rootChildren B count h t = x :=
    (congrArg (rootChildren B count h) tree).trans (rootChildren_parent B count h _ _ _ children)
  have unique : (t.secondTree.postorder.map Job.id).Nodup := postorder_ids (t := t) (by
    rw [typed]
    exact Shape.v19_ids_nodup _ _ _ _)
  rw [treeEq] at unique
  have fullNative : w.length = rounds (Tree.join 0 R g count ch).postorder := by
    rw [← treeEq]
    exact full.trans (rounds_of_shape K family h B t typed)
  have width_eq (i : Fin count) : (ch i).rootJob.spec.outputWidth = k m := by
    change (children i).secondTree.rootJob.spec.outputWidth = _
    rw [secondSpec_tree, (cert i).1, secondOf_regular]
    exact (congrArg Prod.snd (width_output (d := D m) (selected B count) h (depth m))).trans (final_output m)
  have localRead (i : Fin count) (wire : Transcript) (elapsed : wire.length = rounds (children i).secondTree.postorder) :
      doneValue (V19NodeProtocol.observe (x i) ((parentPlan.children i).child B count h)
        (V19NodeProtocol.flattenWire wire)) = nativeIndex (k m) (ch i) wire := by
    let level := (V19SecondPlan.levelPlan B count h (V19SecondPlan.alphabet m count (D m)) (depth m) le_rfl).protocol
    change doneValue (V19NodeProtocol.observe (x i) (final_output m ▸ level : Protocol _ (Bits (k m)) (WireWord _))
      (V19NodeProtocol.flattenWire wire)) = _
    rw [done_cast]
    have law := level_observe B count h (depth m) _ le_rfl (children i) (cert i).1 (cert i).2 wire elapsed
    exact (congrArg (Option.map (fun v : Bits (output m (depth m)) => (final_output m ▸ v : Bits (k m)))) law).trans
      (index_cast (final_output m) (ch i) wire)
  have law := parent_read B count h parentPlan.visits (V19SecondPlan.rootSchedule_order B h _ openings)
    (positiveN K family) le_rfl 0 R g rfl children (fun i => 1+i.val*subtreeSize (depth m))
    (fun i => (cert i).1) width_eq unique x w fullNative localRead
  change V19SecondRootLaw.secondRead B parentPlan (rootChildren B count h t) g w = nativeIndex count t.secondTree w
  rw [childEq, treeEq]
  exact law

private theorem rounds_join {arity : ℕ} (id : ℕ) (R : NodeSpec) (g : Bits R.seedWidth) (ch : Fin arity → Tree) :
    rounds (Tree.join id R g arity ch).postorder = (∑ i, rounds (ch i).postorder) + R.rounds := by
  simp [Tree.join, Tree.postorder, rounds, Job.parent, List.map_flatten, List.map_ofFn, List.sum_flatten, List.sum_ofFn]

/-- The complete second-wire readout in the physical protocol is exactly
the canonical readout, including the public full-length rejection test. -/
theorem read_eq_of_shape (openings : Fin (N K family (m := m)) → Opening B (N K family (m := m)) h (depth m))
    (t : TwoPhaseTape) (typed : NativeTape.Reader.shapeOf t = selectedShape K family h B)
    (padded : PaddedSources m (D m) t) (w : Transcript) :
    (if w.length = (V19Grid.schedule K family).secondRounds m then nativeIndex (N K family (m := m)) t.secondTree w
      else none) =
      V19SecondRootLaw.secondRead B (V19SecondPlan.rootSchedule B h ((V19Grid.schedule K family).inputPred m) openings)
        (rootChildren B (N K family (m := m)) h t) (rootSeed B (N K family (m := m)) (positiveN K family) t) w := by
  by_cases full : w.length = (V19Grid.schedule K family).secondRounds m
  · erw [ite_eq_left full]
    exact (read_eq_full_of_shape K family h B openings t typed padded w full).symm
  · erw [ite_eq_right full]
    let count := N K family (m := m)
    let R := phaseRoot K family B
    let g := rootSeed B count (positiveN K family) t
    let P := V19SecondPlan.rootSchedule B h ((V19Grid.schedule K family).inputPred m) openings
    let todo := V19SecondPlan.order B count h count (depth m)
    let x := rootChildren B count h t
    let p := childrenWire R w
    let u := rootWire R w
    change none = V19SecondRootLaw.secondRead B P x g w
    cases result : V19SecondRootLaw.secondRead B P x g w with
    | none => rfl
    | some i =>
      change ((V19ScheduleRead.read P.visits x p).bind fun z => rootRead R (NativeTargetHash.pack z) g u) = some i at result
      obtain ⟨y,visits,done⟩ := Option.bind_eq_some_iff.mp result
      have pLen := V19PlannedRead.length_of_some P.visits todo (V19SecondPlan.rootSchedule_order B h _ openings) x p y visits
      have uLen := V19SelectedRootRead.rootRead_length R (NativeTargetHash.pack y) g u i done
      obtain ⟨_,children,tape,shapes⟩ := root_data_of_shape K family h B t typed padded
      have native := congrArg TwoPhaseTape.secondTree tape
      have counts (i : Fin count) : rounds (children i).secondTree.postorder = V19SecondPlan.roundsAt B count h (depth m) :=
        V19SecondPlan.native_rounds B count h (depth m) _ le_rfl (children i) (shapes i).1
      have total : (V19Grid.schedule K family).secondRounds m = todo.length + R.rounds := by
        rw [rounds_of_shape K family h B t typed, native]
        change rounds (Tree.join 0 R g count (fun i => (children i).secondTree)).postorder = _
        rw [rounds_join]
        simp only [counts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact congrArg (· + R.rounds) (V19SecondPlan.order_length B count h count (depth m)).symm
      have wire : p ++ u = w := List.take_append_drop _ _
      have length : w.length = todo.length + R.rounds := by
        rw [← wire, List.length_append, pLen, uLen]
      exact (full (length.trans total.symm)).elim

theorem selected_read_eq (openings : Fin (N K family (m := m)) → Opening B (N K family (m := m)) h (depth m))
    (s : SenderTape K family (n := m)) (w : Transcript)
    (full : w.length = (V19Grid.schedule K family).secondRounds m) :
    let t := V19MembershipTape.nativeTape K family h B s
    V19SecondRootLaw.secondRead B (V19SecondPlan.rootSchedule B h ((V19Grid.schedule K family).inputPred m) openings)
      (rootChildren B (N K family (m := m)) h t) (rootSeed B (N K family (m := m)) (positiveN K family) t) w =
        nativeIndex (N K family (m := m)) t.secondTree w := by
  let t := V19MembershipTape.nativeTape K family h B s
  have shape := V19PlannedVisits.nativeTape_shape K family h B s
  obtain ⟨p,children,tree,cert⟩ := selected_root_data K family h B s
  have padded : PaddedSources m (D m) t := by
    unfold t
    rw [tree]
    exact fun i => (cert i).2
  exact read_eq_full_of_shape K family h B openings t shape padded w full

/-- When the actual first opening has passed its compatibility check, the
outer protocol's checked native read is the canonical second readout. -/
theorem selected_checked_read_eq (openings : Fin (N K family (m := m)) → Opening B (N K family (m := m)) h (depth m))
    (H : HonestOpening.Primitives) (first : TwoPhaseCommitment.FirstTree)
    (s : SenderTape K family (n := m)) (w : Transcript)
    (compatible : (first.verify H && (V19MembershipTape.nativeTape K family h B s).imagesMatch H.image first) = true)
    (full : w.length = (V19Grid.schedule K family).secondRounds m) :
    let t := V19MembershipTape.nativeTape K family h B s
    V19FallbackCheckpoint.completedIndex (width := N K family (m := m)) H t first w =
      V19SecondRootLaw.secondRead B (V19SecondPlan.rootSchedule B h ((V19Grid.schedule K family).inputPred m) openings)
        (rootChildren B (N K family (m := m)) h t) (rootSeed B (N K family (m := m)) (positiveN K family) t) w := by
  dsimp only
  unfold V19FallbackCheckpoint.completedIndex
  erw [ite_eq_left compatible]
  exact (selected_read_eq K family h B openings s w full).symm

end Selected

end
end OwfCommit.V19SecondNative
