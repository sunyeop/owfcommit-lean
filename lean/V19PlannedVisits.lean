import V19RecursiveTape
import V19SubtreeWire

/-! Canonical public first-phase visits for the recursively composed protocols. -/
namespace OwfCommit.V19PlannedVisits

open NativeHonestTree NativeSubtreeHiding InterleavedHiding InteractiveHashing V19Parameters
open scoped Classical
noncomputable section

section Clock

variable {I X Y M : Type} [DecidableEq I]

/-- Every surviving branch has the stated number of remaining sender-first
exchanges. An abort can terminate at any point on the public clock. -/
inductive Timed : ℕ → Protocol X Y M → Prop
  | abort (n : ℕ) : Timed n .abort
  | done (out : X → Y) : Timed 0 (.done out)
  | exchange (n : ℕ) (msg : X → M) (next : M → M → Protocol X Y M)
      (tails : ∀ a b, Timed n (next a b)) : Timed (n+1) (.send msg (fun a => .receive (next a)))

private theorem Timed.succ_cases {n : ℕ} {P : Protocol X Y M} (h : Timed (n+1) P) :
    P = .abort ∨ ∃ (msg : X → M) (next : M → M → Protocol X Y M),
      P = .send msg (fun a => .receive (next a)) ∧ ∀ a b, Timed n (next a b) := by
  cases h with
  | abort => exact Or.inl rfl
  | exchange _ msg next tails => exact Or.inr ⟨msg,next,rfl,tails⟩

private theorem Timed.zero_cases {P : Protocol X Y M} (h : Timed 0 P) : P = .abort ∨ ∃ out, P = .done out := by
  cases h with
  | abort => exact Or.inl rfl
  | done out => exact Or.inr ⟨out,rfl⟩

/-- The list fixes the active child at each remaining public exchange.
An abort requires no further visits. -/
def follows : {s : I → Protocol X Y M} → Scheduled s → List I → Prop
  | s, .abort _, [] => ∃ i, s i = .abort
  | s, .abort _, i::_ => s i = .abort
  | _, .done _, [] => True
  | _, .done _, _::_ => False
  | _, .exchange _ _ _ _ _ _, [] => False
  | _, .exchange _ i _ _ _ next, j::todo => i = j ∧ ∀ a b, follows (next a b) todo

private theorem follows_cast {s s' : I → Protocol X Y M} (eq : s = s')
    (P : Scheduled s) (todo : List I) : follows (eq ▸ P) todo ↔ follows P todo := by
  subst s'
  rfl

private theorem schedule_exists (todo : List I) (s : I → Protocol X Y M)
    (timed : ∀ i, Timed (todo.count i) (s i)) : ∃ P : Scheduled s, follows P todo := by
  induction todo generalizing s with
  | nil =>
    by_cases complete : ∀ i, ∃ out, s i = .done out
    · choose out result using complete
      let eq : (fun i => Protocol.done (out i)) = s := (funext result).symm
      exact ⟨eq ▸ Scheduled.done out, (follows_cast eq (.done out) []).2 trivial⟩
    · push Not at complete
      obtain ⟨i,invalid⟩ := complete
      have bottom : Timed 0 (s i) := by simpa using timed i
      obtain aborts | ⟨out,done⟩ := bottom.zero_cases
      · exact ⟨.abort s,i,aborts⟩
      · exact False.elim (invalid out done)
  | cons i todo ih =>
    have here : Timed (todo.count i+1) (s i) := by simpa only [List.count_cons_self] using timed i
    rcases here.succ_cases with rejected | ⟨msg,next,legal,tails⟩
    · exact ⟨.abort s,rejected⟩
    · have continuations (a b : M) : ∃ P : Scheduled (Function.update s i (next a b)), follows P todo := by
        apply ih
        intro j
        by_cases same : j = i
        · subst j
          simpa only [Function.update_self] using tails a b
        · rw [Function.update_of_ne same]
          simpa only [List.count_cons_of_ne (Ne.symm same)] using timed j
      choose P visits using continuations
      exact ⟨.exchange s i msg next legal P, rfl, visits⟩

/-- Assemble an interleaving from its actual public order and the local
protocol clocks. A malformed local continuation becomes a global abort. -/
def assemble (todo : List I) (s : I → Protocol X Y M) (timed : ∀ i, Timed (todo.count i) (s i)) :
    {P : Scheduled s // follows P todo} :=
  ⟨Classical.choose (schedule_exists todo s timed), Classical.choose_spec (schedule_exists todo s timed)⟩

end Clock

section Node

variable {X : Type} {bound : ℕ}

theorem triangular_timed (k m position : ℕ) (label : X → Bits (k+m)) :
    Timed (2*m) (V19NodeProtocol.protocol (bound := bound) k m position label) := by
  induction m generalizing position with
  | zero => exact .done label
  | succ m ih =>
    change Timed (2*m+1+1) (.send (fun _ => WireWord.encode bound [])
      (fun prompt => .receive (fun reply => if WireWord.wire prompt = [] then
        (decodeRow (k+m) position (WireWord.wire reply)).elim .abort (fun row =>
          .send (fun x => WireWord.encode bound [innerProduct (cons true row) (label x)])
            (fun answer => .receive (fun ack =>
              if (WireWord.wire answer).length = 1 ∧ WireWord.wire ack = [] then
                V19NodeProtocol.protocol k m (position+1) (fun x => Fin.tail (label x)) else .abort)))
      else .abort)))
    apply Timed.exchange
    intro a b
    by_cases good : WireWord.wire a = []
    · rw [ite_eq_left good]
      cases hr : decodeRow (k+m) position (WireWord.wire b) with
      | none => exact Timed.abort _
      | some row =>
        apply Timed.exchange
        intro answer ack
        split
        · exact ih (position+1) _
        · exact Timed.abort _
    · rw [ite_eq_right good]
      exact Timed.abort _

theorem native_timed (N : NodeSpec) (read : X → V19NodeProtocol.Tape N) :
    Timed N.rounds (V19NodeProtocol.nativeOn (bound := bound) N read) :=
  triangular_timed N.outputWidth N.challenges 0 _

variable {I : Type} [DecidableEq I] {k : ℕ}

theorem compose_timed (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    {s : I → Protocol X (Bits k) (WireWord bound)} (P : Scheduled s) (todo : List I)
    (order : follows P todo) : Timed (todo.length + N.rounds) (V19SubtreeStep.compose N pack P) := by
  induction P generalizing todo with
  | abort => exact .abort _
  | done out =>
    cases todo with
    | nil =>
      rw [List.length_nil, Nat.zero_add]
      exact native_timed (bound := bound) N
        (fun x : V19SubtreeStep.Tape I X N => (pack (fun i => out i (x.1 i)), x.2))
    | cons => exact False.elim order
  | exchange s i msg nextLocal legal next ih =>
    cases todo with
    | nil => exact False.elim order
    | cons j todo =>
      rw [List.length_cons, Nat.add_right_comm]
      exact .exchange _ _ _ fun a b => ih a b todo (order.2 a b)

end Node

/-! The native first pass visits the sources for each child in child order.
The second pass visits all the internal parents of each child. -/

def pass (arity exchanges : ℕ) : List (Fin arity) :=
  (List.ofFn fun i : Fin arity => List.replicate exchanges i).flatten

theorem pass_count (arity exchanges : ℕ) (i : Fin arity) : (pass arity exchanges).count i = exchanges := by
  simp [pass, List.count_flatten, List.map_ofFn, List.sum_ofFn, List.count_replicate, beq_iff_eq]

theorem pass_length (arity exchanges : ℕ) : (pass arity exchanges).length = arity * exchanges := by
  simp [pass, List.length_flatten, List.map_ofFn, List.sum_ofFn]

def twoPass (arity sources parents : ℕ) : List (Fin arity) := pass arity sources ++ pass arity parents

theorem twoPass_count (arity sources parents : ℕ) (i : Fin arity) :
    (twoPass arity sources parents).count i = sources+parents := by
  simp [twoPass, List.count_append, pass_count]

theorem twoPass_length (arity sources parents : ℕ) :
    (twoPass arity sources parents).length = arity*(sources+parents) := by
  simp [twoPass, pass_length, Nat.mul_add]

section Selected

open V19RecursiveHiding

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

set_option allowUnsafeReducibility true in
attribute [local reducible] V19RecursiveHiding.Tape

/-- Number of source and internal exchanges in one regular child. -/
def clocks : ℕ → ℕ × ℕ
  | 0 => ((V19RecursiveTape.firstSpec A roots normal 0).rounds,0)
  | l+1 => (7*(clocks l).1, 7*(clocks l).2+(V19RecursiveTape.firstSpec A roots normal (l+1)).rounds)

def order (arity level : ℕ) : List (Fin arity) :=
  twoPass arity (clocks A roots normal level).1 (clocks A roots normal level).2

theorem order_count (arity level : ℕ) (i : Fin arity) :
    (order A roots normal arity level).count i = (clocks A roots normal level).1+(clocks A roots normal level).2 :=
  twoPass_count _ _ _ _

theorem order_length (arity level : ℕ) :
    (order A roots normal arity level).length = arity*((clocks A roots normal level).1+(clocks A roots normal level).2) :=
  twoPass_length _ _ _

structure LevelPlan (bound l : ℕ) where
  protocol : Protocol (Tape A roots normal l) (Bits (output n l)) (WireWord bound)
  plan : Plan A roots normal l protocol
  timed : Timed ((clocks A roots normal l).1+(clocks A roots normal l).2) protocol

/-- Build the complete selected first-phase protocol from public visits at
every level, with seven children at each internal node. -/
def levelPlan (bound : ℕ) : (l : ℕ) → l ≤ depth n → LevelPlan A roots normal bound l
  | 0, _ =>
    { protocol := V19SourceProtocol.protocol A roots normal false bound
      plan := .source
      timed := by
        change Timed (V19RecursiveTape.firstSpec A roots normal 0).rounds
          (V19NodeProtocol.nativeOn (V19RecursiveTape.firstSpec A roots normal 0) _)
        exact native_timed _ _ }
  | l+1, valid =>
    let child := levelPlan bound l (Nat.le_of_lt valid)
    let todo := order A roots normal 7 l
    let schedule := assemble todo (fun _ => child.protocol) (fun i => by
      rw [order_count]
      exact child.timed)
    let N := internal n l (thresholdAt A l) false
    { protocol := V19SubtreeStep.compose N NativeTargetHash.pack schedule.1
      plan := .parent valid (fun _ => child.plan) schedule.1
      timed := by
        have h := compose_timed N NativeTargetHash.pack schedule.1 todo schedule.2
        have clock : todo.length + N.rounds = (clocks A roots normal (l+1)).1+(clocks A roots normal (l+1)).2 := by
          dsimp [todo]
          rw [order_length]
          simp only [clocks, Nat.mul_add, Nat.add_assoc, N, V19RecursiveTape.firstSpec]
        exact clock ▸ h }

/-- The selected child visit tree used inside one internal level. -/
def childAssembly (bound level : ℕ) (valid : level ≤ depth n) :
    {P : Scheduled (fun _ : Fin 7 => (levelPlan A roots normal bound level valid).protocol) //
      follows P (order A roots normal 7 level)} :=
  assemble (order A roots normal 7 level) (fun _ => (levelPlan A roots normal bound level valid).protocol) (fun i => by
    rw [order_count]
    exact (levelPlan A roots normal bound level valid).timed)

theorem levelPlan_succ_protocol (bound level : ℕ) (valid : level+1 ≤ depth n) :
    (levelPlan A roots normal bound (level+1) valid).protocol =
      V19SubtreeStep.compose (internal n level (thresholdAt A level) false) NativeTargetHash.pack
        (childAssembly A roots normal bound level (Nat.le_of_lt valid)).1 := rfl

private theorem timed_width {X M : Type} {a b r : ℕ} (width : a = b) (P : Protocol X (Bits a) M)
    (timed : Timed r P) : Timed r (width ▸ P : Protocol X (Bits b) M) := by subst b; exact timed

private def finalPlan (bound : ℕ) : FinalPlan A roots normal bound :=
  let child := levelPlan A roots normal bound (depth n) le_rfl
  ⟨child.protocol,child.plan⟩

private def rootAssembly (bound : ℕ) : {P : Scheduled (fun _ : Fin roots =>
    (finalPlan A roots normal bound).child A roots normal) // follows P (order A roots normal roots (depth n))} :=
  assemble (order A roots normal roots (depth n)) (fun _ => (finalPlan A roots normal bound).child A roots normal) (fun i => by
    rw [order_count]
    let child := levelPlan A roots normal bound (depth n) le_rfl
    exact timed_width (final_output n) child.protocol child.timed)

/-- Canonical schedule for the selected root's actual source and parent passes. -/
def rootSchedule (bound : ℕ) (room : 1 ≤ bound) : RootSchedule A roots normal :=
  { bound := bound
    room := room
    children := fun _ => finalPlan A roots normal bound
    visits := (rootAssembly A roots normal bound).1 }

theorem rootSchedule_order (bound : ℕ) (room : 1 ≤ bound) :
    follows (rootSchedule A roots normal bound room).visits (order A roots normal roots (depth n)) := by
  exact (rootAssembly A roots normal bound).2

theorem rootSchedule_child (bound : ℕ) (room : 1 ≤ bound) (i : Fin roots) :
    ((rootSchedule A roots normal bound room).children i).child A roots normal =
      ((final_output n) ▸ (levelPlan A roots normal bound (depth n) le_rfl).protocol :
        Protocol (Tape A roots normal (depth n)) (Bits (k n)) (WireWord bound)) := rfl

private theorem metadata_clock (jobs : List Job) :
    NativeTreeProtocol.clock (NativeTape.Reader.publicJobs jobs) = rounds jobs := by
  simp [NativeTape.Reader.publicJobs, NativeTreeProtocol.clock, rounds, List.map_map, Function.comp_def]

private theorem clock_append (l r : NativeTape.Reader.Jobs) :
    NativeTreeProtocol.clock (l ++ r) = NativeTreeProtocol.clock l + NativeTreeProtocol.clock r := by
  simp [NativeTreeProtocol.clock]

private theorem clock_flat {arity : ℕ} (jobs : Fin arity → NativeTape.Reader.Jobs) :
    NativeTreeProtocol.clock (List.ofFn jobs).flatten = ∑ i, NativeTreeProtocol.clock (jobs i) := by
  simp [NativeTreeProtocol.clock, List.map_flatten, List.map_ofFn, List.sum_flatten, List.sum_ofFn]

theorem regular_clocks (l id : ℕ) (valid : l ≤ depth n) :
    let shape := Shape.regular (widths d (selected A roots) normal) l id
    NativeTreeProtocol.clock (NativeTape.Reader.firstSources shape) = (clocks A roots normal l).1 ∧
      NativeTreeProtocol.clock (NativeTape.Reader.firstParents shape) = (clocks A roots normal l).2 := by
  induction l generalizing id with
  | zero =>
    constructor
    · simp [Shape.regular, NativeTape.Reader.firstSources, NativeTreeProtocol.clock, clocks]
      rfl
    · rfl
  | succ l ih =>
    let w := widths d (selected A roots) normal
    let ch := fun i : Fin 7 => Shape.regular w l (id+1+i.val*subtreeSize l)
    have next := V19RecursiveTape.firstSpec_selected A roots normal (l+1) valid
    have child (i : Fin 7) := ih (id+1+i.val*subtreeSize l) (Nat.le_of_lt valid)
    have childSrc (i : Fin 7) : NativeTreeProtocol.clock (NativeTape.Reader.firstSources (ch i)) =
        (clocks A roots normal l).1 := (child i).1
    have childPar (i : Fin 7) : NativeTreeProtocol.clock (NativeTape.Reader.firstParents (ch i)) =
        (clocks A roots normal l).2 := (child i).2
    constructor
    · change NativeTreeProtocol.clock (List.ofFn fun i => NativeTape.Reader.firstSources (ch i)).flatten = _
      rw [clock_flat]
      simp only [childSrc, clocks, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    · change NativeTreeProtocol.clock ((List.ofFn fun i => NativeTape.Reader.firstParents (ch i)).flatten ++
        [(id,(w (l+1)).1)]) = _
      rw [clock_append, clock_flat]
      have last : NativeTreeProtocol.clock [(id,(w (l+1)).1)] =
          (V19RecursiveTape.firstSpec A roots normal (l+1)).rounds := by
        simpa [NativeTreeProtocol.clock,w] using congrArg NodeSpec.rounds next
      simp only [childPar, clocks, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, last]
      rfl

/-- Label each native source/parent job by the root child in which it is
stored. The outer parent job is deliberately kept out of this list. -/
def taggedJobs {arity : ℕ} (ch : Fin arity → Tree) : List (Fin arity × Job) :=
  (List.ofFn fun i => (ch i).sources.map (i,·)).flatten ++
    (List.ofFn fun i => (ch i).parents.map (i,·)).flatten

theorem firstOrder_tagged {arity : ℕ} (parent : Job) (ch : Fin arity → Tree) :
    (Tree.parent parent arity ch).firstOrder = (taggedJobs ch).map Prod.snd ++ [parent] := by
  simp [Tree.firstOrder, Tree.sources, Tree.parents, taggedJobs, List.map_flatten,
    List.map_ofFn, Function.comp_def, List.append_assoc]

def taggedVisits {arity : ℕ} (ch : Fin arity → Tree) : List (Fin arity) :=
  visitSchedule ((taggedJobs ch).map fun v => (v.1,v.2.spec))

private theorem visit_tag {I : Type} (i : I) (jobs : List Job) :
    visitSchedule (jobs.map fun j => (i,j.spec)) = List.replicate (rounds jobs) i := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih =>
    rw [show visitSchedule ((j::jobs).map fun j => (i,j.spec)) =
      List.replicate j.spec.rounds i ++ visitSchedule (jobs.map fun j => (i,j.spec)) from rfl, ih]
    simp only [rounds, List.map_cons, List.sum_cons, List.replicate_add]

private theorem flatMap_flatten {S T : Type} (f : S → List T) (x : List (List S)) :
    x.flatten.flatMap f = (x.map fun y => y.flatMap f).flatten := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [List.flatMap_append, ih]

theorem visit_flat {arity : ℕ} (jobs : Fin arity → List Job) (clock : ℕ)
    (size : ∀ i, rounds (jobs i) = clock) :
    visitSchedule (((List.ofFn fun i => (jobs i).map fun j => (i,j.spec))).flatten) = pass arity clock := by
  unfold visitSchedule pass
  simp only [flatMap_flatten, List.map_ofFn, Function.comp_def]
  exact congrArg (fun l : Fin arity → List (Fin arity) => (List.ofFn l).flatten) (funext fun i =>
    (visit_tag i (jobs i)).trans (congrArg (fun k => List.replicate k i) (size i)))

theorem taggedVisits_order {arity l : ℕ} (child : Fin arity → TwoPhaseTape) (image : Message → Message)
    (offset : Fin arity → ℕ) (lValid : l ≤ depth n)
    (shape : ∀ i, NativeTape.Reader.shapeOf (child i) = Shape.regular (widths d (selected A roots) normal) l (offset i)) :
    taggedVisits (fun i => (child i).firstTree image) = order A roots normal arity l := by
  have clock := fun i => regular_clocks A roots normal l (offset i) lValid
  have src (i : Fin arity) : rounds ((child i).firstTree image).sources = (clocks A roots normal l).1 := by
    rw [← metadata_clock, (NativeTape.Reader.firstMetadata image (child i)).1, shape i]
    exact (clock i).1
  have par (i : Fin arity) : rounds ((child i).firstTree image).parents = (clocks A roots normal l).2 := by
    rw [← metadata_clock, (NativeTape.Reader.firstMetadata image (child i)).2, shape i]
    exact (clock i).2
  unfold taggedVisits taggedJobs
  simp only [List.map_append, List.map_flatten, List.map_ofFn, List.map_map, Function.comp_def]
  change _ = pass arity (clocks A roots normal l).1 ++ pass arity (clocks A roots normal l).2
  rw [show ∀ x y : List (Fin arity × NodeSpec), visitSchedule (x ++ y) = visitSchedule x ++ visitSchedule y from
    fun x y => List.flatMap_append .., visit_flat _ _ src, visit_flat _ _ par]

end Selected

section Projection

private theorem flatten_one {T : Type} {arity : ℕ} (f : Fin arity → List T) (i : Fin arity) :
    (List.ofFn fun j => if j = i then f j else []).flatten = f i := by
  induction arity with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ, Fin.succ_ne_zero]
    · have no : (0 : Fin (a+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [List.ofFn_succ, no, ite_false, List.flatten_cons, List.nil_append]
      have jump : ∀ k : Fin a, (if k.succ = j.succ then f k.succ else []) = if k = j then f k.succ else [] := by
        intro k; simp
      simp only [jump]
      exact ih (fun k => f k.succ) j

private theorem filter_pass {arity : ℕ} (jobs : Fin arity → List Job) (i : Fin arity) :
    (((List.ofFn fun j => (jobs j).map (j,·)).flatten).filter (fun v => v.1 = i)).map Prod.snd = jobs i := by
  simp only [List.filter_flatten, List.map_flatten, List.map_ofFn, Function.comp_def]
  have atTag (j : Fin arity) : (((jobs j).map (j,·)).filter (fun v => v.1 = i)).map Prod.snd =
      if j = i then jobs j else [] := by
    by_cases h : j = i <;> simp [List.filter_map, Function.comp_def, h, List.map_map]
  simp only [atTag]
  exact flatten_one jobs i

theorem tagged_child {arity : ℕ} (ch : Fin arity → Tree) (i : Fin arity) :
    ((taggedJobs ch).filter (fun v => v.1 = i)).map Prod.snd = (ch i).firstOrder := by
  unfold taggedJobs Tree.firstOrder
  rw [List.filter_append, List.map_append, filter_pass, filter_pass]

theorem mem_tagged {arity : ℕ} (ch : Fin arity → Tree) (i : Fin arity) (j : Job) :
    (i,j) ∈ taggedJobs ch ↔ j ∈ (ch i).firstOrder := by
  rw [← tagged_child ch i]
  constructor
  · intro h
    exact List.mem_map.mpr ⟨(i,j), List.mem_filter.mpr ⟨h, by simp⟩,rfl⟩
  · rintro h
    obtain ⟨⟨a,k⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨belongs,tag⟩ := List.mem_filter.mp mem
    have eq : a = i := by simpa using tag
    subst a
    exact belongs

private def references : Input → List ℕ
  | .source _ => []
  | .children keys => keys

private theorem rootJob_mem (tree : Tree) : tree.rootJob ∈ tree.firstOrder := by
  cases tree <;> simp [Tree.rootJob, Tree.firstOrder, Tree.sources, Tree.parents]

private theorem firstTree_references (im : Message → Message) (t : TwoPhaseTape) (j : Job)
    (mem : j ∈ (t.firstTree im).firstOrder) (id : ℕ) (ref : id ∈ references j.input) :
    ∃ sought ∈ (t.firstTree im).firstOrder, sought.id = id := by
  induction t generalizing j id with
  | source key word p q =>
    have eq : j = ⟨key,p.spec,.source (im word),p.seed⟩ := by
      simpa [TwoPhaseTape.firstTree, Tree.firstOrder, Tree.sources, Tree.parents] using mem
    subst j
    simp [references] at ref
  | parent key p q arity children ih =>
    let ch := fun i => (children i).firstTree im
    let parent := Job.parent key p.spec (List.ofFn fun i => (ch i).id) p.seed
    have order : ((TwoPhaseTape.parent key p q arity children).firstTree im).firstOrder =
        (taggedJobs ch).map Prod.snd ++ [parent] := firstOrder_tagged parent ch
    rw [order] at mem ⊢
    rcases List.mem_append.mp mem with old | last
    · obtain ⟨⟨i,j'⟩,has,rfl⟩ := List.mem_map.mp old
      have childMem := (mem_tagged ch i j').mp has
      obtain ⟨out,hout,eq⟩ := ih i j' childMem id ref
      exact ⟨out,List.mem_append_left _ (List.mem_map.mpr ⟨(i,out),(mem_tagged ch i out).mpr hout,rfl⟩),eq⟩
    · have eq : j = parent := List.mem_singleton.mp last
      subst j
      change id ∈ List.ofFn (fun i => (ch i).id) at ref
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ref
      refine ⟨(ch i).rootJob, List.mem_append_left _ (List.mem_map.mpr
        ⟨(i,(ch i).rootJob),(mem_tagged ch i _).mpr (rootJob_mem (ch i)),rfl⟩),?_⟩
      cases ch i <;> rfl

theorem owner_exists {I : Type} (fallback : I) (tags : List (I × Job))
    (ids : (tags.map fun pair => pair.2.id).Nodup) :
    ∃ owner : ℕ → I, ∀ v ∈ tags, owner v.2.id = v.1 := by
  let owner := fun id => ((tags.find? (fun v => v.2.id == id)).map Prod.fst).getD fallback
  refine ⟨owner, ?_⟩
  intro v mem
  have all := (List.nodup_map_iff_inj_on (ids.of_map _)).mp ids
  cases h : tags.find? (fun t => t.2.id == v.2.id) with
  | none =>
    have found : (tags.find? fun t => t.2.id == v.2.id).isSome = true :=
      List.find?_isSome.mpr ⟨v,mem,by simp⟩
    simp [h] at found
  | some got =>
    have gotMem := List.mem_of_find?_eq_some h
    have sameID : (got.2.id == v.2.id) = true := List.find?_some (p := fun t : I × Job => t.2.id == v.2.id) h
    have eq : got.2.id = v.2.id := beq_iff_eq.mp sameID
    have same := all got gotMem v mem eq
    simp [owner, h, same]

theorem visits_tagged_owner {arity : ℕ} (ch : Fin arity → Tree) (owner : ℕ → Fin arity)
    (fit : ∀ t ∈ taggedJobs ch, owner t.2.id = t.1) :
    V19SubtreeWire.visits owner ((taggedJobs ch).map Prod.snd) = taggedVisits ch := by
  unfold V19SubtreeWire.visits taggedVisits
  rw [List.map_map]
  apply congrArg visitSchedule
  exact List.map_congr_left fun t ht => by simp [fit t ht]

theorem local_tagged_owner {arity : ℕ} (ch : Fin arity → Tree) (owner : ℕ → Fin arity)
    (fit : ∀ t ∈ taggedJobs ch, owner t.2.id = t.1) (i : Fin arity) :
    localJobs owner i ((taggedJobs ch).map Prod.snd) = (ch i).firstOrder := by
  rw [localJobs, List.filter_map, ← tagged_child ch i]
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro t ht
  simp [fit t ht]

/-- A tagged native child forest gives a closed interleaving profile.
Every input reference belongs to the tag of the job that reads it. -/
theorem tagged_projection {arity : ℕ} (initial : Fin arity) (child : Fin arity → TwoPhaseTape)
    (im : Message → Message)
    (unique : (((taggedJobs (fun i => (child i).firstTree im)).map Prod.snd).map Job.id).Nodup) :
    let ch := fun i => (child i).firstTree im
    let jobs := (taggedJobs ch).map Prod.snd
    ∃ owner : ℕ → Fin arity,
      V19SubtreeWire.visits owner jobs = taggedVisits ch ∧
      (∀ i, localJobs owner i jobs = (ch i).firstOrder) ∧
      ∀ j ∈ jobs, localInput owner j := by
  dsimp only
  let ch := fun i => (child i).firstTree im
  have keys : ((taggedJobs ch).map fun pair => pair.2.id).Nodup := by
    simpa [List.map_map, Function.comp_def] using unique
  obtain ⟨owner,fit⟩ := owner_exists initial (taggedJobs ch) keys
  refine ⟨owner,visits_tagged_owner ch owner fit,local_tagged_owner ch owner fit,?_⟩
  intro j mem
  obtain ⟨⟨i,j'⟩,has,rfl⟩ := List.mem_map.mp mem
  have allRefs (k : ℕ) (ref : k ∈ references j'.input) : owner k = owner j'.id := by
    have childMem := (mem_tagged ch i j').mp has
    obtain ⟨t,tm,id⟩ := firstTree_references im (child i) j' childMem k ref
    exact (id ▸ fit (i,t) ((mem_tagged ch i t).mpr tm)).trans (fit (i,j') has).symm
  cases input : j'.input with
  | source => simp [localInput, input]
  | children keys =>
    simp only [localInput, input]
    intro id ref
    exact allRefs id (by simpa [references,input] using ref)

theorem firstTree_ids (t : TwoPhaseTape) (im : Message → Message) :
    (t.firstTree im).preorderIds = (NativeTape.Reader.shapeOf t).ids := by
  induction t with
  | source => rfl
  | parent id p q ar ch ih =>
    simp only [TwoPhaseTape.firstTree, Tree.join, Tree.preorderIds, NativeTape.Reader.shapeOf,
      Shape.ids, Job.parent, ih]

theorem firstOrder_ids {t : TwoPhaseTape} (im : Message → Message)
    (unique : (NativeTape.Reader.shapeOf t).ids.Nodup) : ((t.firstTree im).firstOrder.map Job.id).Nodup := by
  have perm := ((t.firstTree im).postorder_perm_firstOrder.map Job.id).symm.trans (t.firstTree im).postorder_perm_ids
  rw [firstTree_ids] at perm
  exact perm.nodup_iff.mpr unique

private def shapeArity : Shape → ℕ
  | .source .. => 0
  | .parent _ _ _ m _ => m

private def shapeChildren (arity : ℕ) : Shape → Option (Fin arity → Shape)
  | .source .. => none
  | .parent _ _ _ m ch => if h : arity = m then some (fun i => ch (Fin.cast h i)) else none

private theorem native_root_children (t : TwoPhaseTape) (im : Message → Message)
    {arity height : ℕ} {root : NodeSpec × NodeSpec} {w : ℕ → NodeSpec × NodeSpec}
    (shape : NativeTape.Reader.shapeOf t = Shape.v19 arity height root w) :
    ∃ (parent : Job) (children : Fin arity → TwoPhaseTape),
      t.firstTree im = .parent parent arity (fun i => (children i).firstTree im) ∧
      ∀ i, NativeTape.Reader.shapeOf (children i) = Shape.regular w height (1+i.val*subtreeSize height) := by
  cases t with
  | source => simp [NativeTape.Reader.shapeOf, Shape.v19] at shape
  | parent id p q m ch =>
    have arityEq : m = arity := congrArg shapeArity shape
    subst m
    refine ⟨Job.parent id p.spec (List.ofFn fun i => ((ch i).firstTree im).id) p.seed, ch, rfl, ?_⟩
    have childrenEq := congrArg (shapeChildren arity) shape
    simp only [NativeTape.Reader.shapeOf, Shape.v19, shapeChildren, dite_true, Fin.cast_refl, Option.some.injEq] at childrenEq
    exact congrFun childrenEq

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
  (f : FunctionFamily D) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev arity := V19RecursiveTape.rootCount K f (n := n)

theorem nativeTape_shape (s : V19RecursiveTape.SenderTape K f (n := n)) :
    NativeTape.Reader.shapeOf (V19MembershipTape.nativeTape K f normal A s) =
      tree (D n) (selected A (arity K f (n := n))) normal (Nat.zero_lt_succ _) := by
  unfold V19MembershipTape.nativeTape V19MembershipTape.nativeCoins
  let code := pad (m := n) (inputWidth n (D n))
  let shape := tree (D n) (selected A (arity K f (n := n))) normal (Nat.zero_lt_succ _)
  generalize h : V19Grid.prefixBits _ _ = u
  exact NativeTape.Reader.tree_shape code shape ((TwoPhaseCommitment.splitTape _ _ u).1)

/-- The root schedule's public order and its raw-wire projections are
exactly those of the selected native sender's source and parent jobs. -/
theorem native_visit_projection (s : V19RecursiveTape.SenderTape K f (n := n)) :
    let t := V19MembershipTape.nativeTape K f normal A s
    let im := image (f n)
    let N := arity K f (n := n)
    ∃ (parent : Job) (child : Fin N → TwoPhaseTape) (jobs : List Job) (owner : ℕ → Fin N),
      (t.firstTree im).firstOrder = jobs ++ [parent] ∧
      V19SubtreeWire.visits owner jobs = order A N normal N (depth n) ∧
      (∀ i, localJobs owner i jobs = ((child i).firstTree im).firstOrder) ∧
      ∀ i wire, V19SubtreeWire.history i (order A N normal N (depth n)) wire = wireProjection owner i jobs wire := by
  dsimp only
  let t := V19MembershipTape.nativeTape K f normal A s
  let im := image (f n)
  let N := arity K f (n := n)
  have shape : NativeTape.Reader.shapeOf t = tree (D n) (selected A N) normal (Nat.zero_lt_succ _) :=
    nativeTape_shape K f normal A s
  obtain ⟨parent,child,treeEq,childShape⟩ := native_root_children t im shape
  let ch := fun i => (child i).firstTree im
  let tags := taggedJobs ch
  have nativeOrder : (t.firstTree im).firstOrder = tags.map Prod.snd ++ [parent] := by
    rw [treeEq, firstOrder_tagged]
  have nativeIDs : ((t.firstTree im).firstOrder.map Job.id).Nodup := by
    have perm := ((t.firstTree im).postorder_perm_firstOrder.map Job.id).symm.trans (t.firstTree im).postorder_perm_ids
    have distinct : (t.firstTree im).preorderIds.Nodup := by
      rw [firstTree_ids, shape]
      exact Shape.v19_ids_nodup _ _ _ _
    exact perm.nodup_iff.mpr distinct
  have tagsUnique : (tags.map fun v => v.2.id).Nodup := by
    rw [nativeOrder, List.map_append] at nativeIDs
    simpa [List.map_map, Function.comp_def] using nativeIDs.of_append_left
  obtain ⟨owner,fit⟩ := owner_exists (0 : Fin N) tags tagsUnique
  have orderEq : V19SubtreeWire.visits owner (tags.map Prod.snd) = order A N normal N (depth n) :=
    (visits_tagged_owner ch owner fit).trans
      (taggedVisits_order A N normal child im (fun i => 1+i.val*subtreeSize (depth n)) le_rfl childShape)
  refine ⟨parent,child,tags.map Prod.snd,owner,nativeOrder,orderEq,local_tagged_owner ch owner fit,?_⟩
  intro i wire
  rw [← orderEq, V19SubtreeWire.history_visits]

end Projection

end
end OwfCommit.V19PlannedVisits
