import V19PlannedRead
import V19NativeParentRead

/-! Deterministic alignment of planned subtree outputs and native records. -/
namespace OwfCommit.V19PlannedNative

open ClassicalInteraction InterleavedHiding NativeHonestTree NativeSubtreeHiding InteractiveHashing
open V19PlannedVisits V19NodeProtocol V19Parameters V19RecursiveHiding
open scoped Classical
noncomputable section

def doneValue {Y : Type} : Observation Y → Option Y
  | .done y => some y
  | _ => none

theorem doneValue_some {Y : Type} (a : Observation Y) (y : Y) : doneValue a = some y ↔ a = .done y := by
  cases a <;> simp [doneValue]

/-- Every leaf of the native sender stores the actual padded source. -/
def PaddedSources (n d : ℕ) : TwoPhaseTape → Prop
  | .source _ word _ _ => ∃ x : Bits n, word = pad (inputWidth n d) x
  | .parent _ _ _ _ children => ∀ i, PaddedSources n d (children i)

theorem reader_padded (n d : ℕ) (shape : Shape) :
    ∀ x, PaddedSources n d ((NativeTape.Reader.tree (pad (m := n) (inputWidth n d)) shape).read x) := by
  induction shape with
  | source => intro x; exact ⟨_,rfl⟩
  | parent id p q ar ch ih =>
    intro x
    exact NativeTape.Reader.vec_all (fun i => NativeTape.Reader.tree (pad (m := n) (inputWidth n d)) (ch i))
      (fun _ => PaddedSources n d) ih _

def nativeIndex (width : ℕ) (tree : Tree) (wire : Transcript) : Option (Bits width) :=
  V19NativeParentRead.nativeIndex tree width tree.firstOrder wire

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

abbrev firstSpec := V19RecursiveTape.firstSpec A roots normal

/-- A fixed alphabet accounting for every selected first-phase block. -/
def wireBound (n d : ℕ) : ℕ := max (7 * inputWidth n d) (49 * output n 0)

theorem wireBound_room (n d : ℕ) : 1 ≤ wireBound n d := by
  have pos := output_pos n 0
  have enough : 49 * output n 0 ≤ wireBound n d := Nat.le_max_right _ _
  omega

theorem wireBound_fits (l : ℕ) : 7 * (firstSpec A roots normal l).inputWidth ≤ wireBound n d := by
  cases l with
  | zero => exact Nat.le_max_left _ _
  | succ l =>
    have monotone : output n l ≤ output n 0 := by
      unfold output
      have h := Nat.sub_le (depth n) l
      omega
    change 7*(7*output n l) ≤ _
    have enough : 49 * output n 0 ≤ wireBound n d := Nat.le_max_right _ _
    omega

theorem first_rounds (l id : ℕ) (valid : l ≤ depth n) (t : TwoPhaseTape)
    (typed : NativeTape.Reader.shapeOf t = Shape.regular (widths d (selected A roots) normal) l id) :
    rounds (t.firstTree (image f)).firstOrder = (clocks A roots normal l).1 + (clocks A roots normal l).2 := by
  let T := t.firstTree (image f)
  have metadata := NativeTape.Reader.firstMetadata (image f) t
  have src := (regular_clocks A roots normal l id valid).1
  have par := (regular_clocks A roots normal l id valid).2
  have clock (xs : List Job) : rounds xs = NativeTreeProtocol.clock (NativeTape.Reader.publicJobs xs) := by
    simp [rounds, NativeTape.Reader.publicJobs, NativeTreeProtocol.clock, List.map_map, Function.comp_def]
  change rounds (T.sources ++ T.parents) = _
  have append (xs ys : List Job) : rounds (xs ++ ys) = rounds xs + rounds ys := by simp [rounds]
  rw [append, clock, clock, metadata.1, metadata.2, typed, src, par]

/-- The standalone phase-one source and its native job return precisely
the same completed index on every full local wire. -/
theorem source_observe (bound id : ℕ) (fit : 7*(firstSpec A roots normal 0).inputWidth ≤ bound)
    (x : Bits n) (seed : Bits (firstSpec A roots normal 0).seedWidth) (other : NodeTape)
    (wire : Transcript) (full : wire.length = (firstSpec A roots normal 0).rounds) :
    let t := TwoPhaseTape.source id (pad (inputWidth n d) x) ⟨firstSpec A roots normal 0,seed⟩ other
    doneValue (observe (V19RecursiveTape.read A roots normal 0 t)
      (levelPlan A roots normal bound 0 (Nat.zero_le _)).protocol (flattenWire wire)) =
      nativeIndex (output n 0) (t.firstTree (image f)) wire := by
  dsimp only
  rw [V19RecursiveTape.read_source_padded]
  change doneValue (observe (x,seed) (V19SourceProtocol.protocol A roots normal false bound) (flattenWire wire)) = _
  refine (congrArg doneValue (V19SourceProtocol.observe_source A roots normal false fit x seed wire)).trans ?_
  let N := firstSpec A roots normal 0
  let value := V19SourceProtocol.inputRead A roots normal false x
  let word := image f (pad (inputWidth n d) x)
  let job : Job := ⟨id,N,.source word,seed⟩
  change doneValue (readProgress (N.label value seed) (N.localRun value seed wire)) =
    nativeIndex (output n 0) (.leaf job) wire
  have decoded : decodeBits N.inputWidth word = some value := V19SourceProtocol.decode_source_word A roots normal false x
  have take : wire.take N.rounds = wire := List.take_of_length_le full.le
  have drop : wire.drop N.rounds = [] := List.drop_of_length_le full.le
  unfold nativeIndex V19NativeParentRead.nativeIndex Tree.completedRoot completion
  cases localRun : N.localRun value seed wire with
  | abort => simp [doneValue, readProgress, Tree.firstOrder, Tree.sources, Tree.parents,
      NativeHonestTree.run, Input.read, job, decoded, take, localRun]; rfl
  | send msg => simp [doneValue, readProgress, Tree.firstOrder, Tree.sources, Tree.parents,
      NativeHonestTree.run, Input.read, job, decoded, take, localRun]; rfl
  | complete t =>
    simp [doneValue, readProgress, Tree.firstOrder, Tree.sources, Tree.parents,
      NativeHonestTree.run, Input.read, job, decoded, take, drop, localRun, Tree.id, NodeSpec.record]
    exact (decodeBits_ofFn _).symm

theorem history_length {I : Type} [DecidableEq I] (i : I) (todo : List I) (w : Transcript)
    (full : w.length = todo.length) : (V19SubtreeWire.history i todo w).length = todo.count i := by
  induction todo generalizing w with
  | nil => cases w <;> rfl
  | cons j todo ih =>
    cases w with
    | nil => simp at full
    | cons packet w =>
      have same : w.length = todo.length := Nat.succ.inj full
      by_cases own : j = i
      · subst j
        simp [V19SubtreeWire.history, ih w same]
      · simp [V19SubtreeWire.history, own, ih w same, List.count_cons_of_ne own]

section Children

open V19NativeParentRead (childJobs childIndices collect_some decodeChild findNode_local)

private theorem completion_some {jobs : List Job} {wire : Transcript} {log : List Done} :
    completion jobs wire = some log ↔ NativeHonestTree.run jobs [] wire = .complete log := by
  unfold completion
  cases NativeHonestTree.run jobs [] wire <;> simp

private theorem child_root_owned {arity : ℕ} (owner : ℕ → Fin arity) (ch : Fin arity → Tree)
    (origin : ∀ i, localJobs owner i (childJobs ch) = (ch i).firstOrder) (i : Fin arity) :
    owner (ch i).id = i := by
  have root : (ch i).rootJob ∈ (ch i).firstOrder := by
    cases ch i <;> simp [Tree.rootJob, Tree.firstOrder, Tree.sources, Tree.parents]
  have owned := (List.mem_filter.mp (show (ch i).rootJob ∈ localJobs owner i (childJobs ch) by
    rw [origin]; exact root)).2
  have id : (ch i).rootJob.id = (ch i).id := by cases ch i <;> rfl
  simpa only [decide_eq_true_eq, id] using owned

private theorem projected_index {arity width : ℕ} (owner : ℕ → Fin arity)
    (ch : Fin arity → Tree) (childWire : Transcript) (log : List Done)
    (closed : ∀ j ∈ childJobs ch, localInput owner j)
    (origin : ∀ i, localJobs owner i (childJobs ch) = (ch i).firstOrder)
    (global : completion (childJobs ch) childWire = some log) (i : Fin arity) :
    nativeIndex width (ch i) (wireProjection owner i (childJobs ch) childWire) = decodeChild width ch log i := by
  have projected := project_complete owner (completion_some.mp global) closed i
  simp only [origin, localDone, List.filter_nil] at projected
  have completed := completion_some.mpr projected
  unfold nativeIndex V19NativeParentRead.nativeIndex Tree.completedRoot decodeChild
  rw [completed]
  change (findNode (localDone owner i log) (ch i).id |>.bind (fun r => some r.record) |>.bind
    (fun r => decodeBits width r.index)) = _
  rw [findNode_local owner i log _ (child_root_owned owner ch origin i)]
  cases findNode log (ch i).id <;> rfl

/-- Ordered physical child execution and the combined native prefix read
the same complete tuple, as soon as their local child executions agree. -/
theorem read_children {arity width bound : ℕ} {X : Type}
    {s : Fin arity → Protocol X (Bits width) (WireWord bound)} (P : Scheduled s)
    (todo : List (Fin arity)) (order : follows P todo) (ch : Fin arity → Tree)
    (owner : ℕ → Fin arity) (x : Fin arity → X) (childWire : Transcript)
    (full : childWire.length = todo.length) (sameOrder : V19SubtreeWire.visits owner (childJobs ch) = todo)
    (closed : ∀ j ∈ childJobs ch, localInput owner j)
    (origin : ∀ i, localJobs owner i (childJobs ch) = (ch i).firstOrder)
    (agree : ∀ i, doneValue (observe (x i) (s i) (flattenWire (V19SubtreeWire.history i todo childWire))) =
      nativeIndex width (ch i) (V19SubtreeWire.history i todo childWire)) :
    V19ScheduleRead.read P x childWire = (completion (childJobs ch) childWire).bind (childIndices width ch) := by
  have hist (i : Fin arity) : V19SubtreeWire.history i todo childWire = wireProjection owner i (childJobs ch) childWire := by
    rw [← sameOrder, V19SubtreeWire.history_visits]
  apply Option.ext
  intro out
  rw [V19PlannedRead.read_iff_projected P todo order x childWire full]
  simp_rw [← doneValue_some, agree]
  constructor
  · intro every
    have completeLocal (i : Fin arity) : ∃ log, NativeHonestTree.run (localJobs owner i (childJobs ch))
        (localDone owner i []) (V19SubtreeWire.history i todo childWire) = .complete log := by
      have found := every i
      unfold nativeIndex V19NativeParentRead.nativeIndex Tree.completedRoot at found
      obtain ⟨record,reached,_⟩ := Option.bind_eq_some_iff.mp found
      change (completion (ch i).firstOrder (V19SubtreeWire.history i todo childWire)).bind
        (fun log => (findNode log (ch i).id).bind (fun r => some r.record)) = some record at reached
      obtain ⟨log,completionEq,_⟩ := Option.bind_eq_some_iff.mp reached
      exact ⟨log,by simpa only [origin, localDone, List.filter_nil] using completion_some.mp completionEq⟩
    have glen : childWire.length = (V19SubtreeWire.visits owner (childJobs ch)).length := sameOrder.symm ▸ full
    obtain ⟨log,runEq⟩ := (V19SubtreeWire.complete_iff_histories owner (childJobs ch) [] childWire glen closed).2
      (by simpa only [sameOrder] using completeLocal)
    have completeEq := completion_some.mpr runEq
    rw [completeEq, Option.bind_some, childIndices]
    apply (collect_some _ out).2
    intro i
    rw [← projected_index owner ch childWire log closed origin completeEq i, ← hist]
    exact every i
  · intro success i
    obtain ⟨log,global,found⟩ := Option.bind_eq_some_iff.mp success
    rw [hist, projected_index owner ch childWire log closed origin global i]
    exact (collect_some _ out).1 found i

end Children

set_option allowUnsafeReducibility true in
attribute [local reducible] V19RecursiveHiding.Tape V19RecursiveTape.firstSpec

private def arityOf : Shape → ℕ
  | .source .. => 0
  | .parent _ _ _ a _ => a

private def firstOf : Shape → NodeSpec
  | .source _ p _ => p
  | .parent _ p _ _ _ => p

private def kidsOf (arity : ℕ) : Shape → Option (Fin arity → Shape)
  | .source .. => none
  | .parent _ _ _ a ch => if h : arity = a then some (fun i => ch (Fin.cast h i)) else none

private theorem firstOf_regular (w : ℕ → NodeSpec × NodeSpec) (level id : ℕ) :
    firstOf (Shape.regular w level id) = (w level).1 := by cases level <;> rfl

private theorem rootSpec_of (t : TwoPhaseTape) (im : Message → Message) :
    (t.firstTree im).rootJob.spec = firstOf (NativeTape.Reader.shapeOf t) := by cases t <;> rfl

private theorem tags_childJobs {arity : ℕ} (ch : Fin arity → Tree) :
    (taggedJobs ch).map Prod.snd = V19NativeParentRead.childJobs ch := by
  simp [taggedJobs, V19NativeParentRead.childJobs, List.map_flatten, List.map_ofFn, Function.comp_def]

/-- On every full native first-phase wire, the recursively planned sender
and the serialized native job interpreter return exactly the same optional
root index. This includes invalid wires by equality of their abort support. -/
theorem level_observe (bound : ℕ) (fits : ∀ l ≤ depth n, 7*(firstSpec A roots normal l).inputWidth ≤ bound)
    (level key : ℕ) (valid : level ≤ depth n) (t : TwoPhaseTape)
    (typed : NativeTape.Reader.shapeOf t = Shape.regular (widths d (selected A roots) normal) level key)
    (padded : PaddedSources n d t) (wire : Transcript) (full : wire.length = rounds (t.firstTree (image f)).firstOrder) :
    doneValue (observe (V19RecursiveTape.read A roots normal level t) (levelPlan A roots normal bound level valid).protocol
      (flattenWire wire)) = nativeIndex (output n level) (t.firstTree (image f)) wire := by
  induction level generalizing key t wire with
  | zero =>
    cases t with
    | parent => simp [NativeTape.Reader.shapeOf, Shape.regular] at typed
    | source id word p q =>
      cases p with
      | mk S seed =>
        have spec : S = firstSpec A roots normal 0 := congrArg firstOf typed
        subst S
        obtain ⟨x,rfl⟩ := padded
        have len : wire.length = (firstSpec A roots normal 0).rounds := by
          simpa [TwoPhaseTape.firstTree, Tree.firstOrder, Tree.sources, Tree.parents, rounds] using full
        exact source_observe A roots normal bound id (fits 0 valid) x seed q wire len
  | succ l ih =>
    cases t with
    | source => simp [NativeTape.Reader.shapeOf, Shape.regular] at typed
    | parent id p q ar child =>
      have arity : ar = 7 := congrArg arityOf typed
      subst ar
      cases p with
      | mk S seed =>
        have expected := (congrArg firstOf typed).trans
          (firstOf_regular (widths d (selected A roots) normal) (l+1) key)
        have spec : S = firstSpec A roots normal (l+1) :=
          expected.trans (V19RecursiveTape.firstSpec_selected A roots normal (l+1) valid)
        subst S
        let N := firstSpec A roots normal (l+1)
        let w := widths d (selected A roots) normal
        let t := TwoPhaseTape.parent id ⟨N,seed⟩ q 7 child
        let ch := fun i => (child i).firstTree (image f)
        let jobs := V19NativeParentRead.childJobs ch
        let todo := order A roots normal 7 l
        let validChild : l ≤ depth n := Nat.le_of_lt valid
        let P := childAssembly A roots normal bound l validChild
        let x := fun i => V19RecursiveTape.read A roots normal l (child i)
        let childWire := wire.take (rounds jobs)
        let suffix := wire.drop (rounds jobs)
        have childrenEq := congrArg (kidsOf 7) typed
        simp only [NativeTape.Reader.shapeOf, Shape.regular, kidsOf, dite_true, Fin.cast_refl, Option.some.injEq] at childrenEq
        have childShape (i : Fin 7) : NativeTape.Reader.shapeOf (child i) =
            Shape.regular w l (key+1+i.val*subtreeSize l) := congrFun childrenEq i
        have widths_eq (i : Fin 7) : (ch i).rootJob.spec.outputWidth = output n l := by
          change (child i |>.firstTree (image f)).rootJob.spec.outputWidth = _
          rw [rootSpec_of, childShape, firstOf_regular]
          exact congrArg Prod.fst (width_output (d := d) (selected A roots) normal l)
        have unique := firstOrder_ids (t := t) (image f) (by
          rw [show NativeTape.Reader.shapeOf t = Shape.regular w (l+1) key from typed]
          exact Shape.regular_ids_nodup _ _ _)
        have native : t.firstTree (image f) = Tree.join id N seed 7 ch := rfl
        rw [native, V19NativeParentRead.firstOrder_join, List.map_append] at unique
        have noRepeat : (jobs.map Job.id).Nodup := unique.of_append_left
        have fresh : id ∉ jobs.map Job.id := by
          intro mem
          exact (List.nodup_append.mp unique).2.2 id mem id (by simp [Job.parent]) rfl
        obtain ⟨owner,ordered,origins,closed⟩ := tagged_projection (0 : Fin 7) child (image f)
          (by simpa only [tags_childJobs] using noRepeat)
        simp only [tags_childJobs] at ordered origins closed
        have exactOrder : V19SubtreeWire.visits owner jobs = todo :=
          ordered.trans (taggedVisits_order A roots normal child (image f) _ validChild childShape)
        have size : wire.length = rounds jobs + N.rounds := by
          change wire.length = rounds (t.firstTree (image f)).firstOrder at full
          rw [native, V19NativeParentRead.firstOrder_join] at full
          simpa [rounds, Job.parent] using full
        have cut : childWire.length = rounds jobs := List.length_take_of_le (by omega)
        have tot : childWire.length = todo.length := by
          rw [cut, ← exactOrder, V19SubtreeWire.visits_length]
        have childResults (i : Fin 7) :
            doneValue (observe (x i) (levelPlan A roots normal bound l validChild).protocol
              (flattenWire (V19SubtreeWire.history i todo childWire))) =
            nativeIndex (output n l) (ch i) (V19SubtreeWire.history i todo childWire) := by
          have elapsed := history_length i todo childWire tot
          rw [order_count A roots normal 7 l i] at elapsed
          rw [← first_rounds A roots normal l _ validChild (child i) (childShape i)] at elapsed
          exact ih _ validChild (child i) (childShape i) (padded i) _ elapsed
        have childrenRead := read_children P.1 todo P.2 ch owner x childWire tot exactOrder closed origins childResults
        have glued : childWire ++ suffix = wire := List.take_append_drop _ _
        have nativeResult := V19NativeParentRead.joinIndex_split id N seed ch (output n l) rfl noRepeat
          fresh widths_eq childWire suffix cut
        rw [glued] at nativeResult
        rw [levelPlan_succ_protocol, V19RecursiveTape.read_parent_seeds]
        change doneValue (observe (x,seed) (V19SubtreeStep.compose N NativeTargetHash.pack P.1)
          (flattenWire wire)) = nativeIndex (output n (l+1)) (Tree.join id N seed 7 ch) wire
        conv_lhs => rw [← glued]
        rw [V19PlannedRead.observe_compose N NativeTargetHash.pack (fits _ valid) P.1 todo P.2 (x,seed)
          childWire suffix tot]
        change _ = V19NativeParentRead.nativeIndex (Tree.join id N seed 7 ch) N.outputWidth
          (Tree.join id N seed 7 ch).firstOrder wire
        rw [nativeResult, childrenRead]
        cases result : completion jobs childWire with
        | none => rfl
        | some log =>
          simp only [Option.bind_some]
          cases indices : V19NativeParentRead.childIndices (output n l) ch log with
          | none => rfl
          | some z =>
            change doneValue (readProgress (N.label (NativeTargetHash.pack z) seed)
              (N.localRun (NativeTargetHash.pack z) seed suffix)) =
              V19RootWireLaw.rootRead N (NativeTargetHash.pack z) seed suffix
            unfold V19RootWireLaw.rootRead
            cases N.localRun (NativeTargetHash.pack z) seed suffix <;> rfl

theorem nativeIndex_eq_none_of_length_ne (width : ℕ) (tree : Tree) (wire : Transcript)
    (different : wire.length ≠ rounds tree.firstOrder) : nativeIndex width tree wire = none := by
  unfold nativeIndex V19NativeParentRead.nativeIndex Tree.completedRoot
  cases eq : completion tree.firstOrder wire with
  | none => rfl
  | some log =>
    have path := authentic_iff_complete.mpr (completion_some.mp eq)
    exact (different (V19SubtreeWire.authentic_length path)).elim

end
end OwfCommit.V19PlannedNative
