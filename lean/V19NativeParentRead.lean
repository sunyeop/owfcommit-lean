import V19RootWireLaw

/-! Decode the final native parent job after the ordered child records. -/
namespace OwfCommit.V19NativeParentRead

open InteractiveHashing NativeHonestTree NativeSubtreeHiding V19OpeningLikelihood
open scoped Classical

noncomputable section

def childJobs {arity : ℕ} (ch : Fin arity → Tree) : List Job :=
  (List.ofFn fun i => (ch i).sources).flatten ++ (List.ofFn fun i => (ch i).parents).flatten

theorem firstOrder_join {arity : ℕ} (id : ℕ) (S : NodeSpec) (seed : Bits S.seedWidth) (ch : Fin arity → Tree) :
    (Tree.join id S seed arity ch).firstOrder =
      childJobs ch ++ [Job.parent id S (List.ofFn fun i => (ch i).id) seed] := by
  simp only [Tree.join, Tree.firstOrder, Tree.sources, Tree.parents, childJobs, List.append_assoc]

def nativeIndex (T : Tree) (width : ℕ) (jobs : List Job) (w : Transcript) : Option (Bits width) :=
  (T.completedRoot jobs w).bind (fun r => decodeBits width r.index)

def decodeChild {arity : ℕ} (width : ℕ) (ch : Fin arity → Tree) (log : List Done) (i : Fin arity) : Option (Bits width) :=
  (findNode log (ch i).id).bind (fun r => decodeBits width r.record.index)

def collect {arity : ℕ} {X : Type} (f : Fin arity → Option X) : Option (Fin arity → X) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

theorem collect_some {arity : ℕ} {X : Type} (f : Fin arity → Option X) (x : Fin arity → X) :
    collect f = some x ↔ ∀ i, f i = some (x i) := by
  constructor
  · intro success
    unfold collect at success
    split at success
    · rename_i all
      have eq := Option.some.inj success
      intro i
      exact (Option.some_get (all i)).symm.trans (congrArg (fun y : Fin arity → X => some (y i)) eq)
    · contradiction
  · intro each
    have all (i : Fin arity) : (f i).isSome := by simp [each i]
    rw [collect, dite_eq_left all, Option.some.injEq]
    funext i
    exact Option.some.inj ((Option.some_get (all i)).trans (each i))

def childIndices {arity : ℕ} (width : ℕ) (ch : Fin arity → Tree) (log : List Done) : Option (Fin arity → Bits width) :=
  collect (decodeChild width ch log)

def packCast {arity width : ℕ} {S : NodeSpec} (fit : arity * width = S.inputWidth)
    (x : Fin arity → Bits width) : Bits S.inputWidth :=
  fun i => NativeTargetHash.pack x (Fin.cast fit.symm i)

theorem packCast_wire {arity width : ℕ} {S : NodeSpec} (fit : arity * width = S.inputWidth)
    (x : Fin arity → Bits width) :
    List.ofFn (packCast fit x) = (List.ofFn fun i => List.ofFn (x i)).flatten :=
  (List.ofFn_congr fit (NativeTargetHash.pack x)).symm.trans (V19RootReplay.pack_wire x)

theorem findNode_local {I : Type} [DecidableEq I] (owner : ℕ → I) (i : I) (log : List Done) (id : ℕ)
    (owns : owner id = i) : findNode (localDone owner i log) id = findNode log id := by
  induction log with
  | nil => rfl
  | cons r log ih =>
    by_cases same : r.id = id
    · simp [localDone, findNode, same, owns]
    · have tail : (List.filter (fun x : Done => decide (owner x.id = i)) log).find? (fun d => d.id == id) =
          log.find? (fun d => d.id == id) := ih
      by_cases belongs : owner r.id = i <;> simp [localDone, findNode, same, belongs, tail]

def completionFrom (jobs : List Job) (start : List Done) (w : Transcript) : Option (List Done) :=
  match run jobs start w with
  | .complete records => some records
  | _ => none

theorem completionFrom_nil (jobs : List Job) (w : Transcript) : completionFrom jobs [] w = completion jobs w := by
  unfold completionFrom completion
  cases run jobs [] w <;> rfl

private theorem completionFrom_some {jobs : List Job} {start final : List Done} {w : Transcript} :
    completionFrom jobs start w = some final ↔ Authentic jobs start w final := by
  rw [authentic_iff_complete]
  unfold completionFrom
  cases run jobs start w <;> simp

theorem authentic_length {jobs : List Job} {start final : List Done} {w : Transcript}
    (h : Authentic jobs start w final) : w.length = rounds jobs := by
  induction h with
  | empty => rfl
  | next _ t _ _ _ ih => simp [List.length_append, rounds, ih, exchanges_length, NodeSpec.rounds]

private theorem authentic_append {js ks : List Job} {start mid final : List Done} {p u : Transcript}
    (a : Authentic js start p mid) (b : Authentic ks mid u final) : Authentic (js ++ ks) start (p ++ u) final := by
  induction a with
  | empty => exact b
  | next value t read complete tail ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .next value t read complete (ih b)

private theorem authentic_split {js ks : List Job} {start final : List Done} {w : Transcript}
    (path : Authentic (js ++ ks) start w final) :
    ∃ p u mid, w = p ++ u ∧ Authentic js start p mid ∧ Authentic ks mid u final := by
  induction js generalizing start w with
  | nil => exact ⟨[], w, start, rfl, .empty start, path⟩
  | cons j js ih =>
    cases path with
    | next value t read complete tail =>
      obtain ⟨p,u,mid,wire,a,b⟩ := ih tail
      exact ⟨exchanges 0 t ++ p,u,mid,by rw [wire,List.append_assoc],.next value t read complete a,b⟩

private theorem eq_of_some_iff {X : Type} {a b : Option X} (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | some x => exact ((h x).1 rfl).symm
  | none => cases b with
    | none => rfl
    | some y => exact (h y).2 rfl

theorem completion_append {js ks : List Job} {start : List Done} {p u : Transcript}
    (len : p.length = rounds js) :
    completionFrom (js ++ ks) start (p ++ u) =
      (completionFrom js start p).bind (fun mid => completionFrom ks mid u) := by
  apply eq_of_some_iff
  intro final
  constructor
  · intro complete
    obtain ⟨p',u',mid,wire,a,b⟩ := authentic_split (completionFrom_some.mp complete)
    have len' : p'.length = p.length := (authentic_length a).trans len.symm
    have same : p' = p := by
      have read := congrArg (List.take p.length) wire
      rw [List.take_left, ← len', List.take_left] at read
      exact read.symm
    subst p'
    have tail : u = u' := List.append_cancel_left wire
    subst u'
    rw [completionFrom_some.mpr a, Option.bind_some]
    exact completionFrom_some.mpr b
  · intro complete
    cases preComplete : completionFrom js start p with
    | none => simp [preComplete] at complete
    | some mid =>
      simp only [preComplete, Option.bind_some] at complete
      exact completionFrom_some.mpr (authentic_append (completionFrom_some.mp preComplete) (completionFrom_some.mp complete))

private theorem read_of_width {w : Message} {k : ℕ} (len : w.length = k) :
    ∃ x : Bits k, decodeBits k w = some x := by
  simp [decodeBits, len]

private theorem word_of_read {w : Message} {k : ℕ} {x : Bits k} (read : decodeBits k w = some x) :
    List.ofFn x = w := by
  unfold decodeBits at read
  split at read
  · rename_i len
    have same := Option.some.inj read
    rw [← same]
    exact (List.ofFn_congr len w.get).symm.trans (List.ofFn_get w)
  · contradiction

private theorem rootJob_mem {arity : ℕ} (ch : Fin arity → Tree) (i : Fin arity) :
    (ch i).rootJob ∈ childJobs ch := by
  cases eq : ch i with
  | leaf j =>
    apply List.mem_append_left
    exact List.mem_flatten.mpr ⟨(ch i).sources, List.mem_ofFn.mpr ⟨i,rfl⟩,
      by simp [eq, Tree.rootJob, Tree.sources]⟩
  | parent j a sub =>
    apply List.mem_append_right
    exact List.mem_flatten.mpr ⟨(ch i).parents, List.mem_ofFn.mpr ⟨i,rfl⟩,
      by simp [eq, Tree.rootJob, Tree.parents]⟩

theorem rootJob_id (T : Tree) : T.rootJob.id = T.id := by cases T <;> rfl

private theorem mapM_ofFn {arity : ℕ} {X Y : Type} (f : X → Option Y) (x : Fin arity → X) (y : Fin arity → Y)
    (h : ∀ i, f (x i) = some (y i)) : (List.ofFn x).mapM f = some (List.ofFn y) := by
  induction arity with
  | zero => rfl
  | succ arity ih => simp [List.ofFn_succ, h, ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ)]

private theorem prefix_lookup {arity width : ℕ} (ch : Fin arity → Tree) {log : List Done} {p : Transcript}
    (path : Authentic (childJobs ch) [] p log) (unique : ((childJobs ch).map Job.id).Nodup)
    (widths : ∀ i, (ch i).rootJob.spec.outputWidth = width) :
    ∃ (values : Fin arity → Bits width) (nodes : Fin arity → Done),
      (∀ i, findNode log (ch i).id = some (nodes i)) ∧
      ∀ i, decodeBits width (nodes i).record.index = some (values i) := by
  obtain ⟨C⟩ := authentic_chronology [] path
  have read (i : Fin arity) : ∃ out record, findNode log (ch i).id = some record ∧
      decodeBits width record.record.index = some out := by
    obtain ⟨s,_,id,spec,_,found⟩ := C.lookup unique (rootJob_mem ch i)
    have len : s.done.record.index.length = width := by
      change (List.ofFn s.opening.index).length = width
      rw [List.length_ofFn, spec, widths]
    obtain ⟨x,h⟩ := read_of_width len
    refine ⟨x,s.done,?_,h⟩
    exact (by simpa only [rootJob_id] using found)
  choose values nodes found decoded using read
  exact ⟨values, nodes, found, decoded⟩

private theorem input_read {arity width : ℕ} {S : NodeSpec} (fit : arity * width = S.inputWidth)
    (ch : Fin arity → Tree) (log : List Done) (values : Fin arity → Bits width) (nodes : Fin arity → Done)
    (found : ∀ i, findNode log (ch i).id = some (nodes i))
    (decoded : ∀ i, decodeBits width (nodes i).record.index = some (values i)) :
    ((Input.children (List.ofFn fun i => (ch i).id)).read log).bind (decodeBits S.inputWidth) =
      some (packCast fit values) := by
  have each : (List.ofFn fun i => (ch i).id).mapM (findNode log) = some (List.ofFn nodes) :=
    mapM_ofFn _ _ _ found
  have words : (fun i => (nodes i).record.index) = fun i => List.ofFn (values i) :=
    funext fun i => (word_of_read (decoded i)).symm
  change (((List.ofFn fun i => (ch i).id).mapM (findNode log)).bind
      (fun xs => some ((xs.map fun d => d.record.index).flatten))).bind _ = _
  rw [each, Option.bind_some, Option.bind_some, List.map_ofFn]
  simp only [Function.comp_def, words, ← packCast_wire fit values, decodeBits_ofFn]

private theorem prefix_fresh {arity : ℕ} (ch : Fin arity → Tree) {log : List Done} {p : Transcript}
    (path : Authentic (childJobs ch) [] p log) {id : ℕ} (fresh : id ∉ (childJobs ch).map Job.id) :
    findNode log id = none := by
  obtain ⟨C⟩ := authentic_chronology [] path
  have ids : log.map Done.id = (childJobs ch).map Job.id := by
    calc
      _ = C.slices.map Slice.id := by
        simpa only [List.nil_append, List.map_map, Function.comp_def, Slice.done] using
          congrArg (List.map Done.id) C.records
      _ = _ := by
        simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) C.specs
  apply List.find?_eq_none.mpr
  intro r mem
  have ne : r.id ≠ id := fun eq => fresh (ids ▸ List.mem_map.mpr ⟨r,mem,eq⟩)
  simp [ne]

theorem completion_index (T : Tree) (width : ℕ) (jobs : List Job) (w : Transcript) :
    nativeIndex T width jobs w = (completionFrom jobs [] w).bind (fun ds =>
      (findNode ds T.id).bind (fun r => decodeBits width r.record.index)) := by
  rw [completionFrom_nil]
  unfold nativeIndex Tree.completedRoot findNode
  cases done : completion jobs w with
  | none => rfl
  | some log =>
    change ((log.find? (fun r => r.id == T.id)).bind (fun r => some r.record)).bind
      (fun r => decodeBits width r.index) = (log.find? (fun r => r.id == T.id)).bind _
    cases log.find? (fun r => r.id == T.id) <;> rfl

private theorem last_job_read (j : Job) (log : List Done) (u : Transcript) (input : Bits j.spec.inputWidth)
    (read : (j.input.read log).bind (decodeBits j.spec.inputWidth) = some input)
    (fresh : findNode log j.id = none) :
    (completionFrom [j] log u).bind (fun ds =>
      (findNode ds j.id).bind (fun r => decodeBits j.spec.outputWidth r.record.index)) =
        V19RootWireLaw.rootRead j.spec input j.seed u := by
  by_cases len : u.length = j.spec.rounds
  · have take : u.take j.spec.rounds = u := List.take_of_length_le len.le
    have drop : u.drop j.spec.rounds = [] := List.drop_of_length_le len.le
    unfold V19RootWireLaw.rootRead completionFrom
    rw [run, read, take]
    dsimp only
    cases localRun : j.spec.localRun input j.seed u with
    | abort => rfl
    | send w => rfl
    | complete t =>
      unfold findNode at fresh
      simp [run, drop, findNode, List.find?_append, fresh, NodeSpec.record]
  · have whole : completionFrom [j] log u = none := by
      cases done : completionFrom [j] log u with
      | none => rfl
      | some ds =>
        have size := authentic_length (completionFrom_some.mp done)
        exact (len (by simpa [rounds] using size)).elim
    have tail : V19RootWireLaw.rootRead j.spec input j.seed u = none := by
      unfold V19RootWireLaw.rootRead
      cases localRun : j.spec.localRun input j.seed u with
      | abort => rfl
      | send w => rfl
      | complete t =>
        have same := (complete_exchange 0 (j.spec.label input j.seed) u t localRun).1
        exact (len ((congrArg List.length same).trans (exchanges_length 0 t))).elim
    rw [whole, tail]
    rfl

/-- Execute the final native parent on the packed, decoded child indices.
The equality is total, with malformed child or root blocks returning none. -/
theorem joinIndex_split {arity : ℕ} (id : ℕ) (S : NodeSpec) (seed : Bits S.seedWidth) (ch : Fin arity → Tree)
    (width : ℕ) (fit : arity * width = S.inputWidth) (unique : ((childJobs ch).map Job.id).Nodup)
    (fresh : id ∉ (childJobs ch).map Job.id) (widths : ∀ i, (ch i).rootJob.spec.outputWidth = width)
    (p u : Transcript) (len : p.length = rounds (childJobs ch)) :
    nativeIndex (Tree.join id S seed arity ch) S.outputWidth (Tree.join id S seed arity ch).firstOrder (p ++ u) =
      (completion (childJobs ch) p).bind (fun log => (childIndices width ch log).bind (fun z =>
        V19RootWireLaw.rootRead S (packCast fit z) seed u)) := by
  rw [firstOrder_join, completion_index, completion_append len, Option.bind_assoc,
    ← completionFrom_nil (childJobs ch) p]
  change ((completionFrom (childJobs ch) [] p).bind fun mid =>
    (completionFrom [Job.parent id S (List.ofFn fun i => (ch i).id) seed] mid u).bind (fun ds =>
      (findNode ds id).bind (fun r => decodeBits S.outputWidth r.record.index))) =
    (completionFrom (childJobs ch) [] p).bind _
  cases done : completionFrom (childJobs ch) [] p with
  | none => rfl
  | some log =>
    simp only [Option.bind_some]
    have path := completionFrom_some.mp done
    obtain ⟨values, nodes, found, decoded⟩ := prefix_lookup ch path unique widths
    have kids : childIndices width ch log = some values := by
      refine (collect_some _ _).mpr (fun i => ?_)
      simp only [decodeChild, found i, Option.bind_some, decoded i]
    rw [kids, Option.bind_some]
    exact last_job_read _ _ _ _ (input_read fit ch log values nodes found decoded) (prefix_fresh ch path fresh)

/-- The same wire decomposition with the root block split off from the
actual input wire length, as in `V19RootWireLaw.firstRead`. -/
theorem joinIndex {arity : ℕ} (id : ℕ) (S : NodeSpec) (seed : Bits S.seedWidth) (ch : Fin arity → Tree)
    (width : ℕ) (fit : arity * width = S.inputWidth) (unique : ((childJobs ch).map Job.id).Nodup)
    (fresh : id ∉ (childJobs ch).map Job.id) (widths : ∀ i, (ch i).rootJob.spec.outputWidth = width)
    (w : Transcript) :
    nativeIndex (Tree.join id S seed arity ch) S.outputWidth (Tree.join id S seed arity ch).firstOrder w =
      (completion (childJobs ch) (V19RootWireLaw.childrenWire S w)).bind (fun log =>
        (childIndices width ch log).bind (fun z => V19RootWireLaw.rootRead S (packCast fit z) seed
          (V19RootWireLaw.rootWire S w))) := by
  let p := V19RootWireLaw.childrenWire S w
  let u := V19RootWireLaw.rootWire S w
  by_cases len : p.length = rounds (childJobs ch)
  · have same : p ++ u = w := List.take_append_drop _ _
    exact (congrArg (nativeIndex _ _ _) same.symm).trans (joinIndex_split id S seed ch width fit unique fresh widths p u len)
  · have kids : completion (childJobs ch) p = none := by
      rw [← completionFrom_nil]
      cases done : completionFrom (childJobs ch) [] p with
      | none => rfl
      | some log => exact (len (authentic_length (completionFrom_some.mp done))).elim
    have root : completionFrom (Tree.join id S seed arity ch).firstOrder [] w = none := by
      cases done : completionFrom (Tree.join id S seed arity ch).firstOrder [] w with
      | none => rfl
      | some log =>
        have total := authentic_length (completionFrom_some.mp done)
        rw [firstOrder_join] at total
        have all : w.length = rounds (childJobs ch) + S.rounds := by
          simpa [rounds, Job.parent] using total
        apply (len ?_).elim
        simp only [p, V19RootWireLaw.childrenWire, List.length_take, all, Nat.add_sub_cancel]
        exact min_eq_left (Nat.le_add_right _ _)
    rw [completion_index, root]
    change none = (completion (childJobs ch) p).bind _
    rw [kids]
    rfl

end
end OwfCommit.V19NativeParentRead
