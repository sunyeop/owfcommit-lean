import OwfCommit.Protocol.CompletedRows
import OwfCommit.Opening.OpeningLikelihood

/-! Reconstruct typed child openings from the native first records. -/
namespace OwfCommit.ParsedOpening

open NativeHonestTree NativeNodeHiding NativeTape.Reader InteractiveHashing ClassicalInteraction
open HonestOpening TwoPhaseCommitment ThresholdParameters OpenedRecursion SourceHiding
open RecursiveHiding (thresholdAt thresholdAt_selected)
open OpeningLikelihood
open scoped Classical

noncomputable section

/-- The public serialization of a typed local first record. -/
def recordOf {N : NodeSpec} (o : NodeOpening N) : NodeRecord :=
  ⟨encodeFrom 0 o.wire, List.ofFn o.index, List.ofFn o.seed, N.hashWidth⟩

theorem recordOf_lookup {H : Primitives} (P : NodePrimitives H) {N : NodeSpec}
    (o : NodeOpening N) (x : Bits N.inputWidth)
    (verified : labelMatches H (recordOf o) (List.ofFn x) = true) :
    N.label x o.seed = InteractiveHashing.lookup o.wire o.index := by
  have equal : List.ofFn (InteractiveHashing.lookup o.wire o.index) = List.ofFn (N.label x o.seed) := by
    simpa only [recordOf, labelMatches, beq_iff_eq, P.lookup, P.hash, N.label_wire] using verified
  exact List.ofFn_injective equal.symm

variable {messages : Finset Message} (Q : ReplyPolicy messages)

/-- A node record was emitted by its scheduled job with a positive reply
likelihood. `preceding` is a global prefix, including other subtrees. -/
structure Witness (history : ℕ → Transcript) (log : List Done) (j : Job) where
  node : NodeOpening j.spec
  found : ∃ d, findNode log j.id = some d ∧ d.record = recordOf node
  atHistory : node.preceding = history j.id
  wirePositive : 0 < wireMass Q node.preceding (exchanges 0 node.wire)

def Witness.atSpec {history : ℕ → Transcript} {log : List Done} {j : Job} (w : Witness Q history log j) {S : NodeSpec}
    (eq : j.spec = S) : NodeOpening S := eq ▸ w.node

theorem Witness.atSpec_positive {history : ℕ → Transcript} {log : List Done} {j : Job} (w : Witness Q history log j) {S : NodeSpec}
    (eq : j.spec = S) : 0 < wireMass Q (w.atSpec Q eq).preceding (exchanges 0 (w.atSpec Q eq).wire) := by
  subst S
  exact w.wirePositive

theorem Witness.atSpec_record {history : ℕ → Transcript} {log : List Done} {j : Job} (w : Witness Q history log j) {S : NodeSpec}
    (eq : j.spec = S) {d : Done} (read : findNode log j.id = some d) : d.record = recordOf (w.atSpec Q eq) := by
  subst S
  obtain ⟨other, hout, record⟩ := w.found
  rw [read, Option.some.injEq] at hout
  simpa [Witness.atSpec, hout] using record

theorem Witness.atSpec_history {history : ℕ → Transcript} {log : List Done} {j : Job} (w : Witness Q history log j)
    {S : NodeSpec} (eq : j.spec = S) : (w.atSpec Q eq).preceding = history j.id := by
  subst S
  exact w.atHistory

private theorem unpackList {X : Type} {arity : ℕ} (g : Fin arity → Option X)
    {xs : List X} (h : (List.ofFn g).mapM id = some xs) :
    ∃ out : Fin arity → X, xs = List.ofFn out ∧ ∀ i, g i = some (out i) := by
  induction arity generalizing xs with
  | zero =>
    have empty : xs = [] := by simpa using h.symm
    exact ⟨Fin.elim0, empty, fun i => Fin.elim0 i⟩
  | succ arity ih =>
    rw [List.ofFn_succ, List.mapM_cons] at h
    cases head : g 0 with
    | none => simp [head] at h
    | some x =>
      cases tail : (List.ofFn (fun i : Fin arity => g i.succ)).mapM id with
      | none => simp [head, tail] at h
      | some ys =>
        have eq : x :: ys = xs := by simpa [head, tail] using h
        obtain ⟨out, rfl, each⟩ := ih _ tail
        refine ⟨Fin.cons x out, ?_, ?_⟩
        · rw [← eq, List.ofFn_succ]
          simp
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using head
          · simpa using each i

theorem parentOpen {arity key : ℕ} (image : Message → Message) (log : List Done)
    (p q : NodeTape) (ch : Fin arity → TwoPhaseTape) {pub : FirstTree}
    (emits : (TwoPhaseTape.parent key p q arity ch).firstOpening image log = some pub) :
    ∃ r : Done, ∃ opened : Fin arity → FirstTree,
      findNode log key = some r ∧ pub = .parent r.record arity opened ∧
        ∀ i, (ch i).firstOpening image log = some (opened i) := by
  cases parent : findNode log key with
  | none =>
    simp only [findNode] at parent
    simp [TwoPhaseTape.firstOpening, parent] at emits
  | some r =>
    simp only [findNode] at parent
    cases localList : (List.ofFn fun i => (ch i).firstOpening image log).mapM (fun o => o) with
    | none => simp [TwoPhaseTape.firstOpening, parent, localList] at emits
    | some ls =>
      obtain ⟨opened, rfl, children⟩ := unpackList _ localList
      have eq : FirstTree.parent r.record arity opened = pub := by
        simpa [TwoPhaseTape.firstOpening, parent, localList] using emits
      exact ⟨r,opened,rfl,eq.symm,children⟩

theorem leafOpen {id : ℕ} (image : Message → Message) (log : List Done)
    (x : Message) (p q : NodeTape) {pub : FirstTree}
    (emits : (TwoPhaseTape.source id x p q).firstOpening image log = some pub) :
    ∃ r : Done, findNode log id = some r ∧ pub = .leaf r.record (image x) := by
  cases found : findNode log id with
  | none =>
    simp only [findNode] at found
    simp [TwoPhaseTape.firstOpening, found] at emits
  | some r =>
    simp only [findNode] at found
    exact ⟨r,rfl,by simpa [TwoPhaseTape.firstOpening, found] using emits.symm⟩

theorem first_child_mem {arity : ℕ} (top : Job) (children : Fin arity → NativeHonestTree.Tree)
    (i : Fin arity) {j : Job} (mem : j ∈ (children i).firstOrder) :
    j ∈ (NativeHonestTree.Tree.parent top arity children).firstOrder := by
  rw [NativeHonestTree.Tree.firstOrder, List.mem_append] at mem
  rcases mem with src | par
  · apply List.mem_append_left
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩,src⟩
  · apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩,par⟩

private theorem root_mem (t : NativeHonestTree.Tree) : t.rootJob ∈ t.firstOrder := by
  cases t <;> simp [NativeHonestTree.Tree.rootJob, NativeHonestTree.Tree.firstOrder,
    NativeHonestTree.Tree.sources, NativeHonestTree.Tree.parents]

private theorem decoded_word {n : ℕ} {w : Message} {x : Bits n} (h : decodeBits n w = some x) :
    w = List.ofFn x := by
  unfold decodeBits at h
  split at h
  next length =>
    simp only [Option.some.injEq] at h
    subst x
    exact (List.ofFn_get w).symm.trans (List.ofFn_congr length w.get)
  next => contradiction

section Selected

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

set_option allowUnsafeReducibility true in
attribute [local reducible] OpenedRecursion.Tape

/-- The private tape layout of one selected native subtree, before reading the
first opening. The original leaf value is only used as a positivity witness. -/
inductive Regular : ℕ → TwoPhaseTape → Prop
  | leaf (id : ℕ) (x : Bits n) (p q : NodeTape) (spec : p.spec = source A roots normal false) :
    Regular 0 (.source id (pad (inputWidth n d) x) p q)
  | parent {l : ℕ} (id : ℕ) (p q : NodeTape) (children : Fin 7 → TwoPhaseTape)
      (spec : p.spec = internal n l (thresholdAt A l) false) (legal : ∀ i, Regular l (children i)) :
    Regular (l+1) (.parent id p q 7 children)

/-- Match the actual serialized record and the global preceding history at
every node, using its native job ID to retrieve the chronology. -/
inductive RecordsMatch (history : ℕ → Transcript) :
    {l : ℕ} → TwoPhaseTape → Opening A roots normal l → FirstTree → Prop
  | leaf {id : ℕ} {x word : Message} {p q : NodeTape} {y : Bits d}
      {node : NodeOpening (source A roots normal false)} {record : NodeRecord}
      (same : record = recordOf node) (preceding : node.preceding = history id) :
      RecordsMatch history (.source id x p q) (.leaf y node) (.leaf record word)
  | parent {l id : ℕ} {p q : NodeTape} {ch : Fin 7 → TwoPhaseTape}
      {children : Fin 7 → Opening A roots normal l} {views : Fin 7 → FirstTree}
      {node : NodeOpening (internal n l (thresholdAt A l) false)} {record : NodeRecord}
      (same : record = recordOf node) (preceding : node.preceding = history id)
      (sub : ∀ i, RecordsMatch history (ch i) (children i) (views i)) :
      RecordsMatch history (.parent id p q 7 ch) (.parent children node) (.parent record 7 views)

def Positive (l : ℕ) (history : ℕ → Transcript) (tape : TwoPhaseTape) (pub : FirstTree) : Prop :=
  ∃ o : Opening A roots normal l,
    o.imagesAgree A roots normal pub ∧ pub.index = List.ofFn (o.index A roots normal) ∧
      RecordsMatch A roots normal history tape o pub ∧
      0 < ∑ x, opened A roots normal Q o x

private theorem positive_of_atom {l : ℕ} (o : Opening A roots normal l)
    (x : Tape A roots normal l) (value : 0 < opened A roots normal Q o x) :
    0 < ∑ y, opened A roots normal Q o y :=
  value.trans_le (Finset.single_le_sum (fun u _ => opened_nonneg A roots normal Q o u) (Finset.mem_univ x))

private theorem parseRegular_atom {history : ℕ → Transcript} {l : ℕ} {tape : TwoPhaseTape} (regular : Regular A roots normal l tape)
    {H : Primitives} (primitives : NodePrimitives H) (log : List Done)
    (witness : ∀ j ∈ (tape.firstTree (image f)).firstOrder, Nonempty (Witness Q history log j))
    {pub : FirstTree} (emits : tape.firstOpening (image f) log = some pub) (verified : pub.verify H = true) :
    ∃ o : Opening A roots normal l,
      o.imagesAgree A roots normal pub ∧ pub.index = List.ofFn (o.index A roots normal) ∧
        RecordsMatch A roots normal history tape o pub ∧
        ∃ x : Tape A roots normal l, 0 < opened A roots normal Q o x := by
  induction regular generalizing pub with
  | leaf id x p q spec =>
    obtain ⟨r,found,rfl⟩ := leafOpen (image f) log _ p q emits
    let tree := (TwoPhaseTape.source id (pad (inputWidth n d) x) p q).firstTree (image f)
    obtain ⟨w⟩ := witness tree.rootJob (root_mem tree)
    let node := w.atSpec Q spec
    have record : r.record = recordOf node := w.atSpec_record Q spec found
    have wire : image f (pad (inputWidth n d) x) = List.ofFn (paddedImage f x) :=
      decoded_word (decodeBits_image_pad f x)
    have check : labelMatches H (recordOf node) (List.ofFn (paddedImage f x)) = true := by
      simpa only [FirstTree.verify, record, wire] using verified
    have input := recordOf_lookup primitives node (paddedImage f x) check
    let o : Opening A roots normal 0 := .leaf (f x) node
    refine ⟨o, image_pad f x, ?_, .leaf record (w.atSpec_history Q spec), ⟨(x,fun _ => false),?_⟩⟩
    · change r.record.index = List.ofFn node.index
      rw [record]
      rfl
    · change 0 < leafWeight A roots normal Q (f x) node x /
        Fintype.card (Bits (source A roots normal true).seedWidth)
      have loc := (completed_iff _ _ _ _ _).2 input
      have raw : 0 < leafWeight A roots normal Q (f x) node x := by
        rw [leafWeight_actual]
        simp only [loc.1, loc.2, and_true, ite_true]
        exact div_pos (div_pos (w.atSpec_positive Q spec) (by positivity)) (by positivity)
      exact div_pos raw (by positivity)
  | @parent l id p q ch spec legal ih =>
    obtain ⟨r,pubs,found,rfl,emitsChild⟩ := parentOpen (image f) log p q ch emits
    let tree := (TwoPhaseTape.parent id p q 7 ch).firstTree (image f)
    obtain ⟨w⟩ := witness tree.rootJob (root_mem tree)
    let node := w.atSpec Q spec
    have record : r.record = recordOf node := w.atSpec_record Q spec found
    have checks : labelMatches H r.record ((List.ofFn fun i => (pubs i).index).flatten) = true ∧
        (List.ofFn fun i => (pubs i).verify H).all _root_.id = true := by
      simpa only [FirstTree.verify, Bool.and_eq_true_iff] using verified
    have childrenVerified : ∀ i, (pubs i).verify H = true := by
      intro i
      exact List.all_eq_true.mp checks.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have each (i : Fin 7) := ih i (fun j hj => witness j (first_child_mem tree.rootJob
      (fun k => (ch k).firstTree (image f)) i hj)) (emitsChild i) (childrenVerified i)
    choose children images indices parsed tapes positive using each
    let packed : Bits (internal n l (thresholdAt A l) false).inputWidth :=
      NativeTargetHash.pack (fun i => (children i).index A roots normal)
    have word : ((List.ofFn fun i => (pubs i).index).flatten) = List.ofFn packed := by
      exact (congrArg List.flatten (congrArg List.ofFn (funext indices))).trans
        (RootReplay.pack_wire (fun i => (children i).index A roots normal)).symm
    have check : labelMatches H (recordOf node) (List.ofFn packed) = true := by
      simpa only [record, word] using checks.1
    have loc := (completed_iff _ _ _ _ _).2 (recordOf_lookup primitives node packed check)
    let o : Opening A roots normal (l+1) := .parent children node
    refine ⟨o,⟨rfl,images⟩, ?_, .parent record (w.atSpec_history Q spec) parsed, ⟨(tapes,fun _ => false),?_⟩⟩
    · change r.record.index = List.ofFn node.index
      rw [record]
      rfl
    · change 0 < parentWeight A roots normal Q children node tapes /
        Fintype.card (Bits (internal n l (thresholdAt A l) true).seedWidth)
      unfold parentWeight parentOpeningWeight
      erw [ite_eq_left loc]
      exact div_pos (mul_pos (div_pos (w.atSpec_positive Q spec) (by positivity))
        (Finset.prod_pos fun i _ => positive i)) (by positivity)

theorem parseRegular {history : ℕ → Transcript} {l : ℕ} {tape : TwoPhaseTape} (regular : Regular A roots normal l tape)
    {H : Primitives} (primitives : NodePrimitives H) (log : List Done)
    (witness : ∀ j ∈ (tape.firstTree (image f)).firstOrder, Nonempty (Witness Q history log j))
    {pub : FirstTree} (emits : tape.firstOpening (image f) log = some pub) (verified : pub.verify H = true) :
    Positive Q A roots normal l history tape pub := by
  obtain ⟨o,images,index,parsed,x,hx⟩ := parseRegular_atom Q A roots normal regular primitives log witness emits verified
  exact ⟨o,images,index,parsed,positive_of_atom Q A roots normal o x hx⟩

theorem regularReader (l id : ℕ) (valid : l ≤ depth n)
    (t : Bits (NativeTape.Reader.tree (pad (m := n) (inputWidth n d))
      (Shape.regular (widths d (selected A roots) normal) l id)).width) :
    Regular A roots normal l ((NativeTape.Reader.tree (pad (m := n) (inputWidth n d))
      (Shape.regular (widths d (selected A roots) normal) l id)).read t) := by
  induction l generalizing id with
  | zero => exact .leaf _ _ _ _ rfl
  | succ l ih =>
    let W := widths d (selected A roots) normal
    let each (i : Fin 7) := NativeTape.Reader.tree (pad (m := n) (inputWidth n d))
      (Shape.regular W l (id+1+i.val*subtreeSize l))
    let cs := vec 7 each
    let seeds := (seed (W (l+1)).1).pair (seed (W (l+1)).2)
    let parsed := (cs.pair seeds).read t
    change Regular A roots normal (l+1) (.parent id parsed.2.1 parsed.2.2 7 parsed.1)
    refine .parent id _ _ _ ?_ ?_
    · change (W (l+1)).1 = _
      have small : l < depth n := valid
      simp only [W,widths,dite_eq_left small,thresholdAt_selected A roots small]
    · exact vec_all each (fun _ => Regular A roots normal l) (fun _ bits => ih _ (Nat.le_of_succ_le valid) bits)
        ((splitTape cs.width seeds.width t).1)

end Selected

private theorem cast_recordOf {N S : NodeSpec} (eq : N = S) (o : NodeOpening N) :
    recordOf (eq ▸ o : NodeOpening S) = recordOf o := by cases eq; rfl

private theorem cast_preceding {N S : NodeSpec} (eq : N = S) (o : NodeOpening N) :
    (eq ▸ o : NodeOpening S).preceding = o.preceding := by cases eq; rfl

private theorem cast_positive {N S : NodeSpec} (eq : N = S) (o : NodeOpening N)
    (pos : 0 < wireMass Q o.preceding (exchanges 0 o.wire)) :
    let u : NodeOpening S := eq ▸ o
    0 < wireMass Q u.preceding (exchanges 0 u.wire) := by cases eq; exact pos

theorem witnesses {jobs : List Job} {pre wire : Transcript} {records : List Done}
    (C : Chronology pre jobs [] wire records) (pos : 0 < wireMass Q pre wire)
    (ids : (jobs.map Job.id).Nodup) :
    ∀ j ∈ jobs, Nonempty (Witness Q (precedingAt pre C.slices) records j) := by
  intro j hj
  obtain ⟨part,_,eq,preceding,find,positive⟩ := C.positive_lookup Q pos ids hj
  let o : NodeOpening j.spec := eq ▸ part.opening
  refine ⟨⟨o, ⟨part.done,find,(cast_recordOf eq part.opening).symm⟩, ?_, cast_positive Q eq part.opening positive⟩⟩
  exact (cast_preceding eq part.opening).trans preceding.symm

private theorem wellFormed_unique (log : WidthLog) (jobs : List Job) (legal : wellFormed log jobs)
    (initial : (log.map Prod.fst).Nodup) : (log.map Prod.fst ++ jobs.map Job.id).Nodup := by
  induction jobs generalizing log with
  | nil => simpa using initial
  | cons j jobs ih =>
    have none : log.find? (fun d => d.1 == j.id) = none := by simpa using legal.2.1
    have fresh : j.id ∉ log.map Prod.fst := by
      intro mem
      obtain ⟨entry,inLog,key⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp none entry inLog (beq_iff_eq.mpr key)
    have grown : ((log ++ [j.publicWidth]).map Prod.fst).Nodup := by
      simp [List.nodup_append, initial, Job.publicWidth]
      intro a b mem same
      exact fresh (List.mem_map.mpr ⟨(a,b),mem,same⟩)
    simpa only [List.map_append, List.map_cons, List.map_nil, Job.publicWidth, List.append_assoc,
      List.singleton_append] using ih _ legal.2.2 grown

section Checkpoint

open TwoPhaseReplay PrefixHiding

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev sched := ProtocolGrid.schedule K f
private abbrev S := (sched K f).setup n
private abbrev T := RootReplay.selectedCode K f h A
private abbrev N := (sched K f).inputPred n+1
private abbrev Sender := Bits ((S K f (n := n)).senderCoins ((sched K f).treeSender n))
private abbrev TapeShape := ThresholdParameters.tree (d n) (selected A (N K f (n := n))) h (Nat.zero_lt_succ _)
private abbrev Src := pad (m := n) (inputWidth n (d n))
private abbrev TapeReader := NativeTape.Reader.sender (Src (d := d) (n := n)) (TapeShape K f h A) (N K f (n := n))

private theorem limit : (TapeReader K f h A).width ≤ (sched K f).treeSender n := by
  rw [ProtocolGrid.senderMax_eq K f n h]
  exact ProtocolGrid.senderWidth_le (d n) _ h (selected A _)

private abbrev shortened (s : Sender K f (n := n)) :=
  ProtocolGrid.prefixBits (limit K f h A) ((S K f).senderTreeTape s)

theorem nativeTape_regular (s : Sender K f (n := n)) :
    ∃ p q : NodeTape, ∃ children : Fin (N K f (n := n)) → TwoPhaseTape,
      MembershipTape.nativeTape K f h A s = .parent 0 p q (N K f (n := n)) children ∧
        ∀ i, Regular A (N K f (n := n)) h (depth n) (children i) := by
  let W := widths (d n) (selected A (N K f (n := n))) h
  let reader (i : Fin (N K f (n := n))) := NativeTape.Reader.tree (Src (d := d) (n := n))
    (Shape.regular W (depth n) (1+i.val*subtreeSize (depth n)))
  let cs := vec (N K f (n := n)) reader
  let first := rootSpec n (N K f (n := n)) (selected A (N K f (n := n))).2.2 (Nat.zero_lt_succ _) false
  let second := rootSpec n (N K f (n := n)) (selected A (N K f (n := n))).2.2 (Nat.zero_lt_succ _) true
  let seeds := (seed first).pair (seed second)
  let readerCore := cs.pair seeds
  let fallback := (bits (N K f (n := n))).pair (bits (N K f (n := n)))
  let core := (splitTape readerCore.width fallback.width (shortened K f h A s)).1
  let parsed := readerCore.read core
  refine ⟨parsed.2.1,parsed.2.2,parsed.1,rfl,?_⟩
  exact vec_all reader (fun _ => Regular A (N K f (n := n)) h (depth n))
    (fun _ t => regularReader A _ h _ _ le_rfl t) ((splitTape cs.width seeds.width core).1)

private theorem nativeTape_legal (s : Sender K f (n := n)) :
    wellFormed [] ((MembershipTape.nativeTape K f h A s).firstTree (image (f n))).firstOrder := by
  let H := NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash
  have layout := NativeTreeProtocol.publicLayout (Src (d := d) (n := n)) (TapeShape K f h A) H
    (image_width (f n)) (fun x => pad_width (Nat.le_max_left n (d n)) x)
    (grid_wellFormed (selected A (N K f (n := n))) h (Nat.zero_lt_succ _)).1
    (grid_wellFormed (selected A (N K f (n := n))) h (Nat.zero_lt_succ _)).2
    (width := (sched K f).inputPred n) ⟨rfl,rfl⟩
  exact layout.firstJobs (shortened K f h A s)

include h A in
theorem scheduled_primitives : (sched K f).primitives n =
    NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash := by
  let P : Grid n (ProtocolGrid.rootPred F n+1) → ∀ {H input r₁ r₂ s r}, TreeCode H input r₁ r₂ s r → Prop :=
    fun _ H _ _ _ _ _ _ => H = NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash
  exact ProtocolGrid.threshold_induction K f n h (ScheduledSecurity.selectedIndex K f h A) 0 P (fun _ => rfl)

private abbrev ActualRaw := Raw (S K f (n := n)) (messages := messages) (r₁ := (sched K f).firstRounds n)
  (sender := (sched K f).treeSender n)

private abbrev firstRun (a : ActualRaw (messages := messages) K f (n := n)) :=
  weightedPrefix Q ((T K f h A).firstSend ((S K f).senderTreeTape a.1)) ((sched K f).firstRounds n) [] a.2.1

private theorem firstRun_positive (a : ActualRaw (messages := messages) K f (n := n))
    (positive : 0 < (firstCheckpoint Q (S K f) (T K f h A) a).2) :
    0 < wireMass Q [] (firstRun Q K f h A a).1 := by
  have first : 0 < (firstRun Q K f h A a).2 := by
    by_contra! nonpositive
    have zero : (firstRun Q K f h A a).2 = 0 :=
      le_antisymm nonpositive (weightedPrefix_nonneg Q _ _ _ _)
    simp only [firstRun] at zero
    simp only [firstCheckpoint, zero, zero_mul, ite_self, lt_self_iff_false] at positive
  obtain ⟨wire,same,_,mass⟩ := weightedPrefix_suffix Q ((T K f h A).firstSend ((S K f).senderTreeTape a.1))
    ((sched K f).firstRounds n) [] a.2.1
  have hs : (firstRun Q K f h A a).1 = wire := by simpa using same
  change (firstRun Q K f h A a).2 = _ at mass
  rw [mass] at first
  split_ifs at first
  · rwa [hs]
  · exact False.elim ((lt_irrefl _) first)

private theorem checkpoint_native_open (a : ActualRaw (messages := messages) K f (n := n))
    (positive : 0 < (firstCheckpoint Q (S K f) (T K f h A) a).2) :
    ∃ σ opened, (S K f).recordedFirst (T K f h A) (firstCheckpoint Q (S K f) (T K f h A) a).1 = some (σ,opened) ∧
      ∃ log,
        completion ((MembershipTape.nativeTape K f h A a.1).firstTree (image (f n))).firstOrder
          (firstRun Q K f h A a).1 = some log ∧
        (MembershipTape.nativeTape K f h A a.1).firstOpening (image (f n)) log = some ((T K f h A).firstProof opened) := by
  obtain ⟨σ,opened,recorded,decodes⟩ := OpeningMembership.checkpoint_decoded Q (S K f) (T K f h A) a positive
  have canonical := congrArg (Option.map (T K f h A).firstProof) decodes
  rw [SelectedOpening.selected_firstDecode K f h A] at canonical
  change TreeOpeningCodec.firstDecode ((T K f h A).firstOpen ((S K f).senderTreeTape a.1)
    (firstRun Q K f h A a).1) = some ((T K f h A).firstProof opened) at canonical
  rw [SelectedOpening.selected_firstOpen K f h A a.1] at canonical
  let tape := MembershipTape.nativeTape K f h A a.1
  cases complete : completion (tape.firstTree (image (f n))).firstOrder (firstRun Q K f h A a).1 with
  | none => simp [tape, complete, TreeOpeningCodec.firstDecode, TreeOpeningCodec.readFirst, TreeOpeningCodec.finish] at canonical
  | some log =>
    cases emits : tape.firstOpening (image (f n)) log with
    | none => simp [tape, complete, emits, TreeOpeningCodec.firstDecode, TreeOpeningCodec.readFirst, TreeOpeningCodec.finish] at canonical
    | some pub =>
      have eq : pub = (T K f h A).firstProof opened := by simpa [tape, complete, emits] using canonical
      exact ⟨σ,opened,recorded,log,rfl,emits.trans (congrArg some eq)⟩

/-- The positive selected checkpoint supplies a typed complete first
opening for every child. The continuation schedule remains a separate input. -/
structure ParsedAt (prior : Transcript) where
  children : Fin (N K f (n := n)) → Opening A (N K f (n := n)) h (depth n)
  positive : ∀ i, 0 < ∑ x, opened A (N K f (n := n)) h Q (children i) x
  disclosed : ∀ σ r, (S K f).recordedFirst (T K f h A) prior = some (σ,r) →
    ∃ top, ∃ ch : Fin (N K f (n := n)) → FirstTree,
      (T K f h A).firstProof r = .parent top _ ch ∧ ∀ i, (children i).imagesAgree A (N K f (n := n)) h (ch i)
  raw : ActualRaw (messages := messages) K f (n := n)
  rawPrefix : (firstCheckpoint Q (S K f) (T K f h A) raw).1 = prior
  rawPositive : 0 < (firstCheckpoint Q (S K f) (T K f h A) raw).2
  log : List Done
  chronology : Chronology [] ((MembershipTape.nativeTape K f h A raw.1).firstTree (image (f n))).firstOrder []
    (firstRun Q K f h A raw).1 log
  childTapes : Fin (N K f (n := n)) → TwoPhaseTape
  nativeRoot : ∃ p q : NodeTape, MembershipTape.nativeTape K f h A raw.1 = .parent 0 p q (N K f (n := n)) childTapes
  records : ∀ σ r, (S K f).recordedFirst (T K f h A) prior = some (σ,r) →
    ∃ top, ∃ ch : Fin (N K f (n := n)) → FirstTree,
      (T K f h A).firstProof r = .parent top _ ch ∧ ∀ i,
        RecordsMatch A (N K f (n := n)) h (precedingAt [] chronology.slices) (childTapes i) (children i) (ch i)

theorem checkpoint_parsed (a : ActualRaw (messages := messages) K f (n := n))
    (positive : 0 < (firstCheckpoint Q (S K f) (T K f h A) a).2) :
    Nonempty (ParsedAt Q K f h A (firstCheckpoint Q (S K f) (T K f h A) a).1) := by
  let tape := MembershipTape.nativeTape K f h A a.1
  let tree := tape.firstTree (image (f n))
  obtain ⟨σ,opened,written,log,complete,emits⟩ := checkpoint_native_open Q K f h A a positive
  have phase : run tree.firstOrder [] (firstRun Q K f h A a).1 = .complete log := by
    change completion tree.firstOrder (firstRun Q K f h A a).1 = some log at complete
    unfold completion at complete
    split at complete <;> simp_all
  have auth := (NativeSubtreeHiding.authentic_iff_complete).2 phase
  obtain ⟨chrono⟩ := authentic_chronology [] auth
  have unique : (tree.firstOrder.map Job.id).Nodup := by
    simpa using wellFormed_unique [] _ (nativeTape_legal K f h A a.1) (by simp)
  have weight := firstRun_positive Q K f h A a positive
  have nodes := witnesses Q chrono weight unique
  obtain ⟨head,_,_,_,verified,_,_,_⟩ := (S K f).recordedFirst_fields (T K f h A) written
  have checked : ((T K f h A).firstProof opened).verify
      (NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash) = true :=
    (scheduled_primitives K f h A) ▸ verified
  obtain ⟨p,q,ch,shape,regular⟩ := nativeTape_regular K f h A a.1
  rw [shape] at emits
  obtain ⟨top,pubs,_,matchPub,parts⟩ := parentOpen (image (f n)) log p q ch emits
  rw [matchPub] at checked
  have checks : (List.ofFn fun i => (pubs i).verify
      (NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash)).all id = true := by
    simp only [FirstTree.verify, Bool.and_eq_true_iff] at checked
    exact checked.2
  have child (i : Fin (N K f (n := n))) := parseRegular Q A _ h (regular i)
    (NativeTreeProtocol.nodePrimitives (image (f n)) (K.target n) ToeplitzMask.bitHash) log
    (fun j hj => nodes j (by
      have subset := first_child_mem ((TwoPhaseTape.parent 0 p q (N K f (n := n)) ch).firstTree (image (f n))).rootJob
        (fun k => (ch k).firstTree (image (f n))) i hj
      dsimp only [tree,tape]
      rwa [shape])) (parts i) (List.all_eq_true.mp checks _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  choose openings images recordIndex parsed positiveNodes using child
  have sameOpening (σ' : Bits (N K f (n := n))) (r : (T K f h A).First)
      (recorded : (S K f).recordedFirst (T K f h A) (firstCheckpoint Q (S K f) (T K f h A) a).1 = some (σ',r)) :
      r = opened := by
    rw [written, Option.some.injEq, Prod.mk.injEq] at recorded
    exact recorded.2.symm
  refine ⟨{
    children := openings
    positive := positiveNodes
    raw := a
    rawPrefix := rfl
    rawPositive := positive
    log := log
    chronology := chrono
    childTapes := ch
    nativeRoot := ⟨p,q,shape⟩
    disclosed := ?_
    records := ?_ }⟩
  · intro σ' r recorded
    exact ⟨top.record,pubs,(congrArg (T K f h A).firstProof (sameOpening σ' r recorded)).trans matchPub,images⟩
  · intro σ' r recorded
    exact ⟨top.record,pubs,(congrArg (T K f h A).firstProof (sameOpening σ' r recorded)).trans matchPub,parsed⟩

/-- A group of positive measured mass has a raw checkpoint in its support,
which suffices to recover its public typed first opening. -/
theorem group_parsed {L : Type} [Fintype L] (tag : CompletedRows.Tag K f (n := n) (messages := messages) L)
    (t : ↥(CompletedRows.groups K f h A Q tag))
    (positive : 0 < measuredWeight Q (S K f) (T K f h A) (CompletedRows.groupOf K f h A Q tag) t) :
    Nonempty (ParsedAt Q K f h A t.val.1) := by
  let classify := CompletedRows.groupOf K f h A Q tag
  have witness : ∃ a : ActualRaw (messages := messages) K f (n := n),
      classify a = t ∧ 0 < (firstCheckpoint Q (S K f) (T K f h A) a).2 := by
    by_contra absent
    have lh : measuredWeight Q (S K f) (T K f h A) classify t ≤ 0 := by
      unfold measuredWeight SharedHiding.mean
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      refine Finset.sum_nonpos fun s _ => Finset.sum_nonpos fun p _ => ?_
      split
      next same => exact le_of_not_gt (fun hp => absent ⟨(s,p),same,hp⟩)
      next _ => exact le_rfl
    exact (not_lt_of_ge lh) positive
  obtain ⟨a,same,ha⟩ := witness
  have publicPrefix : (firstCheckpoint Q (S K f) (T K f h A) a).1 = t.val.1 :=
    congrArg (fun x : ↥(CompletedRows.groups K f h A Q tag) => x.val.1) same
  exact publicPrefix ▸ checkpoint_parsed Q K f h A a ha

/-- Combine the parsed checkpoint with a separately realized second-phase
child schedule. No collision or likelihood estimate is supplied by the caller. -/
def ParsedAt.toOpenedAt {prior : Transcript} (O : ParsedAt Q K f h A prior)
    (schedule : RootSchedule A h ((sched K f).inputPred n))
    (agrees : ∀ i, (schedule.children i).opening = O.children i) : CompletedRows.OpenedAt K f h A Q prior where
  schedule := schedule
  positive i := agrees i ▸ O.positive i
  disclosed σ r hd := by
    obtain ⟨top,ch,same,images⟩ := O.disclosed σ r hd
    exact ⟨top,ch,same,fun i => agrees i ▸ images i⟩

end Checkpoint

end
end OwfCommit.ParsedOpening
