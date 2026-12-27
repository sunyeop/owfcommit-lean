import OwfCommit.Trees.NativeHonestTree

/-!
# Authentic openings from native job logs

The node equation is proved at the actual local wire. Completed child
readouts are preserved when the phase log is extended.
-/

namespace OwfCommit.NativeHonestTree

open InteractiveHashing HonestOpening ClassicalInteraction

/-- Pure agreement of the public node primitives with triangular
back-substitution and the padded hash implementation. -/
structure NodePrimitives (H : Primitives) : Prop where
  lookup : ∀ (N : NodeSpec) (t : PublicTranscript N.challenges N.outputWidth) (d : Bits N.outputWidth),
    H.ihLabel (encodeFrom 0 t) (List.ofFn d) = List.ofFn (InteractiveHashing.lookup t d)
  hash : ∀ (N : NodeSpec) (seed : Bits N.seedWidth) (input : Bits N.inputWidth),
    H.nodeHash N.hashWidth (List.ofFn seed) (List.ofFn input) =
      List.ofFn (NativeIHSource.matrixHash seed input : Bits N.hashWidth)

private theorem local_equation (H : Primitives) (P : NodePrimitives H) (j : Job)
    (input : Bits j.spec.inputWidth) (t : PublicTranscript j.spec.challenges j.spec.outputWidth)
    (ok : j.spec.localRun input j.seed (exchanges 0 t) = .complete t) :
    labelMatches H (j.spec.record input j.seed t) (List.ofFn input) = true := by
  have h := (j.spec.localRun_opening input j.seed _ _ ok).2
  simp only [verifyWireLabel, NodeSpec.record, wireLookup_encode, beq_iff_eq, Option.some.injEq] at h
  simp only [labelMatches, NodeSpec.record, P.lookup, P.hash, beq_iff_eq]
  exact h

def findNode (log : List Done) (id : ℕ) : Option Done := log.find? (fun d => d.id == id)

private theorem find_append_of_some (p q : List Done) (id : ℕ) (d : Done)
    (h : findNode p id = some d) : findNode (p++q) id = some d := by
  simp [findNode, List.find?_append, show p.find? (fun d => d.id == id) = some d from h]

private theorem mapM_eq_of_some {A B : Type} (f g : A → Option B) (l : List A) (out : List B)
    (h : l.mapM f = some out) (agree : ∀ a b, f a = some b → g a = some b) :
    l.mapM g = some out := by
  induction l generalizing out with
  | nil => exact h
  | cons a l ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [List.mapM_cons, ha, hl] at h
      | some bs =>
        simp [List.mapM_cons, ha, hl] at h
        subst out
        simp [List.mapM_cons, agree a b ha, ih bs hl]

private theorem input_append_of_some (input : Input) (log suffix : List Done) (w : Message)
    (h : input.read log = some w) : input.read (log++suffix) = some w := by
  cases input with
  | source => exact h
  | children ids =>
    unfold Input.read at h ⊢
    change (ids.mapM fun i => findNode log i).bind (fun d => some (d.map fun d => d.record.index).flatten) = _ at h
    change (ids.mapM fun i => findNode (log++suffix) i).bind
      (fun d => some (d.map fun d => d.record.index).flatten) = _
    cases found : ids.mapM (fun i => findNode log i) with
    | none => simp [found] at h
    | some ds =>
      have ext := mapM_eq_of_some _ _ _ _ found (fun i d => find_append_of_some log suffix i d)
      simpa only [found, ext] using h

private theorem decodeBits_word {n : ℕ} {w : Message} {x : Bits n} (h : decodeBits n w = some x) :
    w = List.ofFn x := by
  unfold decodeBits at h
  split at h
  next length =>
    simp only [Option.some.injEq] at h
    subst x
    exact (List.ofFn_get w).symm.trans (List.ofFn_congr length w.get)
  next => contradiction

private theorem findNode_none_of_fresh (log : List Done) (id : ℕ)
    (h : ((log.map Done.publicWidth).find? (fun d => d.1 == id)).isNone) : findNode log id = none := by
  have noneEq : ((log.map Done.publicWidth).find? (fun d => d.1 == id)) = none := by
    cases found : (log.map Done.publicWidth).find? (fun d => d.1 == id) <;> simp_all
  unfold findNode
  apply List.find?_eq_none.mpr
  intro d hd
  exact List.find?_eq_none.mp noneEq d.publicWidth (List.mem_map.mpr ⟨d,hd,rfl⟩)

/-- Interpret transcript and bit widths with the public node parameters.
In particular (hashLength) cannot select a different verifier. -/
def NodeSpec.validRecord (N : NodeSpec) (r : NodeRecord) : Bool :=
  (r.hashLength == N.hashWidth) && (r.index.length == N.outputWidth) &&
    (r.seed.length == N.seedWidth) &&
    (decodeFrom N.challenges N.outputWidth 0 r.transcript).isSome

theorem NodeSpec.valid_own_record (N : NodeSpec) (x : Bits N.inputWidth) (s : Bits N.seedWidth)
    (t : PublicTranscript N.challenges N.outputWidth) : N.validRecord (N.record x s t) = true := by
  simp [NodeSpec.validRecord, NodeSpec.record]

theorem NodeSpec.checked_record_fields (N : NodeSpec) (r : NodeRecord)
    (ok : N.validRecord r = true) :
    r.hashLength = N.hashWidth ∧ r.index.length = N.outputWidth ∧ r.seed.length = N.seedWidth ∧
      ∃ t : PublicTranscript N.challenges N.outputWidth,
        decodeFrom N.challenges N.outputWidth 0 r.transcript = some t := by
  simp only [NodeSpec.validRecord, Bool.and_eq_true_iff, beq_iff_eq] at ok
  refine ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ?_⟩
  cases parsed : decodeFrom N.challenges N.outputWidth 0 r.transcript with
  | none => simp [parsed] at ok
  | some t => exact ⟨t,rfl⟩

/-- The authentic record and exact local input are both read from the
original completed phase log. This fact is independent of which opening
tree is assembled from those records later. -/
def VerifiedJob (H : Primitives) (log : List Done) (j : Job) : Prop :=
  ∃ d input, findNode log j.id = some d ∧ j.input.read log = some input ∧
    labelMatches H d.record input = true ∧ d.record.index.length = j.spec.outputWidth ∧
    input.length = j.spec.inputWidth ∧ j.spec.validRecord d.record = true

/-- Convert every successful native local replay to the public equation on
the completed phase log. A child lookup that succeeded at the current node
still reads that same output in the completed log. -/
theorem Authentic.verifiedJobs {H : Primitives} (P : NodePrimitives H)
    {jobs : List Job} {log : List Done} {wire : Transcript} {final : List Done}
    (execution : Authentic jobs log wire final) (legal : wellFormed (log.map Done.publicWidth) jobs) :
    ∀ j ∈ jobs, VerifiedJob H final j := by
  induction execution with
  | empty => simp
  | @next j jobs log tail final input t read checked rest ih =>
    let record : Done := ⟨j.id,j.spec.record input j.seed t⟩
    have width : record.publicWidth = j.publicWidth := by
      simp [record, Done.publicWidth, Job.publicWidth, NodeSpec.record]
    have nextLegal : wellFormed ((log ++ [record]).map Done.publicWidth) jobs := by
      simpa [List.map_append, width] using legal.2.2
    intro sought h
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨after, layout, _⟩ := rest.appended
      change final = (log ++ [record]) ++ after at layout
      have got : findNode final sought.id = some record := by
        rw [layout, List.append_assoc]
        have fresh := findNode_none_of_fresh log sought.id legal.2.1
        change log.find? (fun d => d.id == sought.id) = none at fresh
        rw [findNode, List.find?_append, fresh]
        simp [record]
      have earlier : sought.input.read log = some (List.ofFn input) := by
        cases r : sought.input.read log with
        | none => simp [r] at read
        | some msg =>
          have decoded : decodeBits sought.spec.inputWidth msg = some input := by simpa [r] using read
          rw [decodeBits_word decoded]
      have gotInput : sought.input.read final = some (List.ofFn input) := by
        rw [layout, List.append_assoc]
        exact input_append_of_some sought.input log ([record] ++ after) _ earlier
      exact ⟨record, _, got, gotInput, local_equation H P sought input t checked, congrArg Prod.snd width,
        List.length_ofFn, sought.spec.valid_own_record _ _ _⟩
    · exact ih nextLegal sought h

/-! Projecting a globally interleaved history onto one independent subtree. -/

/-- A sender job belongs to a subtree whose children are all local to it. -/
def Input.localTo (keep : ℕ → Bool) : Input → Prop
  | .source _ => True
  | .children keys => ∀ k ∈ keys, keep k = true

private theorem find_filtered (keep : ℕ → Bool) (log : List Done) {key : ℕ}
    (own : keep key = true) : findNode (log.filter fun d => keep d.id) key = findNode log key := by
  induction log with
  | nil => rfl
  | cons d log ih =>
    by_cases same : d.id = key
    · simp [findNode, same, own]
    · cases hd : keep d.id <;> simp [findNode, same, hd] at ih ⊢ <;> exact ih

private theorem mapM_same {X Y : Type} (f g : X → Option Y) (l : List X)
    (eq : ∀ x ∈ l, f x = g x) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, eq a (by simp), ih (fun x hx => eq x (by simp [hx]))]

/-- Read only the owned ancestor outputs when a job resumes after other
subtrees ran. The exact input message is invariant under this projection. -/
theorem input_keep (keep : ℕ → Bool) (input : Input) (log : List Done) (own : input.localTo keep) :
    input.read (log.filter fun d => keep d.id) = input.read log := by
  cases input with
  | source => rfl
  | children ids =>
    change ((ids.mapM fun k => findNode (log.filter fun d => keep d.id) k).bind
        (fun ds => some (ds.map fun d => d.record.index).flatten)) =
      ((ids.mapM fun k => findNode log k).bind (fun ds => some (ds.map fun d => d.record.index).flatten))
    rw [mapM_same _ _ ids (fun k hk => find_filtered keep log (own k hk))]

/-- Extract the full public exchanges owned by one subtree in their original
order, retaining its exact receiver rows and acknowledgments. -/
def projectWire (keep : ℕ → Bool) : List Job → Transcript → Transcript
  | [], _ => []
  | j :: jobs, wire =>
    let later := projectWire keep jobs (wire.drop j.spec.rounds)
    if keep j.id then wire.take j.spec.rounds ++ later else later

/-- Authentic execution projects onto any subtree closed under its input
dependencies. This connects the time-interleaved native sender to the local
transcript condition in the statistical product lemma. -/
theorem Authentic.project {jobs : List Job} {log : List Done} {wire : Transcript} {final : List Done}
    (a : Authentic jobs log wire final) (keep : ℕ → Bool)
    (dependencies : ∀ j ∈ jobs, keep j.id = true → j.input.localTo keep) :
    Authentic (jobs.filter fun j => keep j.id) (log.filter fun d => keep d.id)
      (projectWire keep jobs wire) (final.filter fun d => keep d.id) := by
  induction a with
  | empty => exact .empty _
  | @next j jobs log tail final input t read checked rest ih =>
    have ih := ih (fun j hj => dependencies j (List.mem_cons_of_mem _ hj))
    have len : (exchanges 0 t).length = j.spec.rounds := exchanges_length 0 t
    have take : (exchanges 0 t ++ tail).take j.spec.rounds = exchanges 0 t := by rw [← len]; simp
    have drop : (exchanges 0 t ++ tail).drop j.spec.rounds = tail := by rw [← len]; simp
    cases h : keep j.id with
    | false =>
      simpa [List.filter_cons, projectWire, drop, h, List.filter_append] using ih
    | true =>
      have localInput := input_keep keep j.input log (dependencies j (List.mem_cons_self) h)
      have readLocal : (j.input.read (log.filter fun d => keep d.id)).bind
          (decodeBits j.spec.inputWidth) = some input := by rw [localInput, read]
      simp only [List.filter_cons, h, projectWire, take, drop, ite_true]
      refine .next input t readLocal checked ?_
      simpa [List.filter_append, h] using ih

/-! Reassemble the public recursive openings from the original phase logs. -/

def Tree.rootJob : Tree → Job
  | .leaf j | .parent j _ _ => j

private theorem Tree.root_mem_first (T : Tree) : T.rootJob ∈ T.firstOrder := by
  cases T <;> simp [Tree.rootJob, Tree.firstOrder, Tree.sources, Tree.parents]

private theorem Tree.root_mem_second (T : Tree) : T.rootJob ∈ T.postorder := by
  cases T <;> simp [Tree.rootJob, Tree.postorder]

private theorem Tree.child_mem_first {job : Job} {arity : ℕ} {child : Fin arity → Tree}
    (i : Fin arity) {j : Job} (h : j ∈ (child i).firstOrder) : j ∈ (Tree.parent job arity child).firstOrder := by
  simp only [Tree.firstOrder, List.mem_append, Tree.sources, Tree.parents] at h ⊢
  rcases h with h | h
  · exact Or.inl (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩)
  · exact Or.inr (Or.inl (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩))

private theorem Tree.child_mem_second {job : Job} {arity : ℕ} {child : Fin arity → Tree}
    (i : Fin arity) {j : Job} (h : j ∈ (child i).postorder) : j ∈ (Tree.parent job arity child).postorder := by
  simp only [Tree.postorder, List.mem_append]
  exact Or.inl (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩)

private theorem mapM_ofFn_some {A B : Type} {k : ℕ} (f : A → Option B)
    (g : Fin k → A) (h : Fin k → B) (eq : ∀ i, f (g i) = some (h i)) :
    (List.ofFn g).mapM f = some (List.ofFn h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.ofFn_succ, List.mapM_cons, eq, ih (fun i => g i.succ) (fun i => h i.succ) (fun i => eq i.succ)]

private theorem mapM_flatten_some {A B : Type} (f : A → Option B) (xs : List (List A)) (ys : List (List B))
    (eq : xs.mapM (fun l => l.mapM f) = some ys) : xs.flatten.mapM f = some ys.flatten := by
  induction xs generalizing ys with
  | nil => cases eq; rfl
  | cons hd tl ih =>
    cases hr : hd.mapM f with
    | none => simp [List.mapM_cons, hr] at eq
    | some inst =>
      cases ht : tl.mapM (fun l => l.mapM f) with
      | none => simp [List.mapM_cons, hr, ht] at eq
      | some rest =>
        simp [List.mapM_cons, hr, ht] at eq
        subst ys
        simp [List.flatten_cons, List.mapM_append, hr, ih rest ht]

private theorem mapM_flatten_ofFn {A B : Type} {k : ℕ} (f : A → Option B)
    (g : Fin k → List A) (h : Fin k → List B) (eq : ∀ i, (g i).mapM f = some (h i)) :
    (List.ofFn g).flatten.mapM f = some (List.ofFn h).flatten :=
  mapM_flatten_some f _ _ (mapM_ofFn_some _ g h eq)

def readRecord (log : List Done) (j : Job) : Option NodeRecord := (findNode log j.id).map Done.record

/-- Reading the job IDs back out of the final log returns the append order.
Freshness is checked before appending each native record. -/
theorem Authentic.record_order {jobs : List Job} {log : List Done} {wire : Transcript} {final : List Done}
    (a : Authentic jobs log wire final) (legal : wellFormed (log.map Done.publicWidth) jobs) :
    ∃ appended, final = log ++ appended ∧
      jobs.mapM (readRecord final) = some (appended.map Done.record) := by
  induction a with
  | empty log => exact ⟨[], (List.append_nil _).symm, rfl⟩
  | @next j jobs log tail final input t read checked rest ih =>
    let d : Done := ⟨j.id,j.spec.record input j.seed t⟩
    have width : d.publicWidth = j.publicWidth := by
      simp [d, Done.publicWidth, Job.publicWidth, NodeSpec.record]
    have next : wellFormed ((log ++ [d]).map Done.publicWidth) jobs := by
      simpa [List.map_append, width] using legal.2.2
    obtain ⟨after, finalEq, records⟩ := ih next
    change final = (log ++ [d]) ++ after at finalEq
    have find : findNode final j.id = some d := by
      have fresh : log.find? (fun e => e.id == j.id) = none :=
        findNode_none_of_fresh log j.id legal.2.1
      rw [finalEq, List.append_assoc, findNode, List.find?_append, fresh]
      simp [d]
    refine ⟨d :: after, ?_, ?_⟩
    · simpa [List.append_assoc] using finalEq
    · simp [List.mapM_cons, records, readRecord, find]

private theorem Authentic.records_exact {jobs : List Job} {wire : Transcript} {final : List Done}
    (a : Authentic jobs [] wire final) (legal : wellFormed [] jobs) :
    jobs.mapM (readRecord final) = some (final.map Done.record) := by
  obtain ⟨new, eq, h⟩ := a.record_order legal
  have same : final = new := by simpa using eq
  rw [same] at h ⊢
  exact h

open TwoPhaseCommitment (FirstTree)

/-- Extract the public shape of a native tape. This reads no tape bits. -/
def TwoPhaseTape.publicShape : TwoPhaseTape → Shape
  | .source id _ p q => .source id p.spec q.spec
  | .parent id p q arity child => .parent id p.spec q.spec arity (fun i => (child i).publicShape)

/-- A first opening must use the shape and widths fixed before the session.
The public node parameters determine how each local transcript is parsed. -/
def Shape.validFirst : Shape → FirstTree → Bool
  | .source _ p _, .leaf r y => p.validRecord r && (y.length == p.inputWidth)
  | .parent _ p _ arity child, .parent r arity' sub =>
    if h : arity = arity' then
      p.validRecord r && (((List.ofFn fun i => (sub i).index).flatten).length == p.inputWidth) &&
        (List.ofFn fun i => (child i).validFirst (sub (Fin.cast h i))).all id
    else false
  | _, _ => false

/-- A second opening also uses the predeclared arities and second-phase
widths. The first projection is checked separately before executing it. -/
def Shape.validSecond : Shape → HonestOpening.Tree → Bool
  | .source _ _ q, .leaf _ r _ x => q.validRecord r && (x.length == q.inputWidth)
  | .parent _ _ q arity child, .parent _ r arity' sub =>
    if h : arity = arity' then
      q.validRecord r && ((childInput HonestOpening.Tree.secondIndex sub).length == q.inputWidth) &&
        (List.ofFn fun i => (child i).validSecond (sub (Fin.cast h i))).all id
    else false
  | _, _ => false

/-- The log readouts determine the roots and recursive openings of both
phases, and all local equations hold against the original log dependencies. -/
structure Assembled (H : Primitives) (T : TwoPhaseTape) (first second : List Done)
    (t : HonestOpening.Tree) (p q : Done) : Prop where
  firstRoot : findNode first (T.firstTree H.image).id = some p
  secondRoot : findNode second T.secondTree.id = some q
  firstIndex : p.record.index = t.firstIndex
  secondIndex : q.record.index = t.secondIndex
  firstOpening : T.firstOpening H.image first = some (FirstTree.ofTree t)
  secondOpening : T.opening H.image first second = some t
  equations : LocalEquations H t
  images : T.imagesMatch H.image (FirstTree.ofTree t) = true
  firstSources : (T.firstTree H.image).sources.mapM (readRecord first) =
    some (FirstTree.sources (FirstTree.ofTree t))
  firstParents : (T.firstTree H.image).parents.mapM (readRecord first) =
    some (FirstTree.parents (FirstTree.ofTree t))
  secondRecords : T.secondTree.postorder.mapM (readRecord second) = some (NativeHonestTree.secondRecords t)
  firstWidth : p.record.index.length = (T.firstTree H.image).rootJob.spec.outputWidth
  secondWidth : q.record.index.length = T.secondTree.rootJob.spec.outputWidth
  validFirst : T.publicShape.validFirst (FirstTree.ofTree t) = true
  validSecond : T.publicShape.validSecond t = true

/-- Reconstruct the authentic recursive opening using only local equations
for the native scheduled jobs. In particular the second leaf equation uses
the same preimage whose image actually appeared in the first opening. -/
theorem assemble (H : Primitives) (T : TwoPhaseTape) (first second : List Done)
    (firstJobs : ∀ j ∈ (T.firstTree H.image).firstOrder, VerifiedJob H first j)
    (secondJobs : ∀ j ∈ T.secondTree.postorder, VerifiedJob H second j) :
    ∃ t p q, Assembled H T first second t p q := by
  classical
  induction T with
  | source id x tape₁ tape₂ =>
    let tree := TwoPhaseTape.source id x tape₁ tape₂
    obtain ⟨p,y,findP,readP,eqP,widthP,lenP,okP⟩ := firstJobs _ (Tree.root_mem_first (tree.firstTree H.image))
    obtain ⟨q,w,findQ,readQ,eqQ,widthQ,lenQ,okQ⟩ := secondJobs _ (Tree.root_mem_second tree.secondTree)
    change findNode first id = some p at findP
    change findNode second id = some q at findQ
    change some (H.image x) = some y at readP
    change some x = some w at readQ
    cases readP
    cases readQ
    refine ⟨.leaf p.record q.record (H.image x) x, p, q, findP, findQ, rfl, rfl, ?_, ?_,
      .leaf p.record q.record x eqP eqQ, ?_, ?_, rfl, ?_, widthP, widthQ, ?_, ?_⟩
    · change (findNode first id).bind (fun d => some (FirstTree.leaf d.record (H.image x))) = _
      rw [findP]
      rfl
    · unfold findNode at findP findQ
      simp [TwoPhaseTape.opening, findP, findQ]
    · simp [TwoPhaseTape.imagesMatch, FirstTree.ofTree]
    · change [({ id := id, spec := tape₁.spec, input := .source (H.image x), seed := tape₁.seed } : Job)].mapM
        (readRecord first) = some [p.record]
      simp [readRecord, findP]
    · change [({ id := id, spec := tape₂.spec, input := .source x, seed := tape₂.seed } : Job)].mapM
        (readRecord second) = some [q.record]
      simp [readRecord, findQ]
    · change (tape₁.spec.validRecord p.record && (H.image x).length == tape₁.spec.inputWidth) = true
      have h : (H.image x).length = tape₁.spec.inputWidth := lenP
      exact Bool.and_eq_true_iff.mpr ⟨okP,beq_iff_eq.mpr h⟩
    · change (tape₂.spec.validRecord q.record && x.length == tape₂.spec.inputWidth) = true
      have h : x.length = tape₂.spec.inputWidth := lenQ
      exact Bool.and_eq_true_iff.mpr ⟨okQ,beq_iff_eq.mpr h⟩
  | parent id tape₁ tape₂ arity child ih =>
    let T := TwoPhaseTape.parent id tape₁ tape₂ arity child
    obtain ⟨p,y,findP,readP,eqP,widthP,lenP,okP⟩ := firstJobs _ (Tree.root_mem_first (T.firstTree H.image))
    obtain ⟨q,w,findQ,readQ,eqQ,widthQ,lenQ,okQ⟩ := secondJobs _ (Tree.root_mem_second T.secondTree)
    have children (i : Fin arity) := ih i
      (fun j hj => firstJobs j (Tree.child_mem_first i hj))
      (fun j hj => secondJobs j (Tree.child_mem_second i hj))
    choose t ps qs hs using children
    change findNode first id = some p at findP
    change findNode second id = some q at findQ
    let sources₁ : Fin arity → ℕ := fun i => ((child i).firstTree H.image).id
    let sources₂ : Fin arity → ℕ := fun i => (child i).secondTree.id
    have args₁ := mapM_ofFn_some (findNode first) sources₁ ps (fun i => (hs i).firstRoot)
    have args₂ := mapM_ofFn_some (findNode second) sources₂ qs (fun i => (hs i).secondRoot)
    have argEq₁ : (List.ofFn (fun i => (ps i).record.index)).flatten =
        childInput HonestOpening.Tree.firstIndex t := by
      unfold childInput
      rw [show (fun i => (ps i).record.index) = (fun i => (t i).firstIndex) from
        funext fun i => (hs i).firstIndex]
    have argEq₂ : (List.ofFn (fun i => (qs i).record.index)).flatten =
        childInput HonestOpening.Tree.secondIndex t := by
      unfold childInput
      rw [show (fun i => (qs i).record.index) = (fun i => (t i).secondIndex) from
        funext fun i => (hs i).secondIndex]
    have in₁ : childInput HonestOpening.Tree.firstIndex t = y := by
      change ((List.ofFn sources₁).mapM (findNode first)).bind
        (fun found => some (found.map fun d => d.record.index).flatten) = some y at readP
      rw [args₁] at readP
      simp only [Option.bind_some, Option.some.injEq, List.map_ofFn] at readP
      exact argEq₁.symm.trans readP
    have in₂ : childInput HonestOpening.Tree.secondIndex t = w := by
      change ((List.ofFn sources₂).mapM (findNode second)).bind
        (fun found => some (found.map fun d => d.record.index).flatten) = some w at readQ
      rw [args₂] at readQ
      simp only [Option.bind_some, Option.some.injEq, List.map_ofFn] at readQ
      exact argEq₂.symm.trans readQ
    let parent := HonestOpening.Tree.parent p.record q.record arity t
    refine ⟨parent,p,q,findP,findQ,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,widthP,widthQ,?_,?_⟩
    · have sub := mapM_ofFn_some (fun o : Option FirstTree => o) _ _ (fun i => (hs i).firstOpening)
      change (TwoPhaseTape.parent id tape₁ tape₂ arity child).firstOpening H.image first = _
      unfold findNode at findP
      simp [TwoPhaseTape.firstOpening, findP, sub, parent, FirstTree.ofTree]
    · have sub := mapM_ofFn_some (fun o : Option HonestOpening.Tree => o) _ _ (fun i => (hs i).secondOpening)
      change (TwoPhaseTape.parent id tape₁ tape₂ arity child).opening H.image first second = _
      unfold findNode at findP findQ
      simp [TwoPhaseTape.opening, findP, findQ, sub, parent]
    · exact .parent p.record q.record _ (in₁.symm ▸ eqP) (in₂.symm ▸ eqQ) (fun i => (hs i).equations)
    · simpa [TwoPhaseTape.imagesMatch, parent, FirstTree.ofTree] using (fun i : Fin arity => (hs i).images)
    · exact mapM_flatten_ofFn _ _ _ (fun i => (hs i).firstSources)
    · have childOrder := mapM_flatten_ofFn _ _ _ (fun i => (hs i).firstParents)
      let top := Job.parent id tape₁.spec (List.ofFn sources₁) tape₁.seed
      change ((List.ofFn fun i => ((child i).firstTree H.image).parents).flatten ++ [top]).mapM
        (readRecord first) = some ((List.ofFn fun i => FirstTree.parents (FirstTree.ofTree (t i))).flatten ++ [p.record])
      simp [List.mapM_append, childOrder, readRecord, top, Job.parent, findP]
    · have childOrder := mapM_flatten_ofFn _ _ _ (fun i => (hs i).secondRecords)
      let top := Job.parent id tape₂.spec (List.ofFn sources₂) tape₂.seed
      change ((List.ofFn fun i => (child i).secondTree.postorder).flatten ++ [top]).mapM
        (readRecord second) = some ((List.ofFn fun i => secondRecords (t i)).flatten ++ [q.record])
      simp [List.mapM_append, childOrder, readRecord, top, Job.parent, findQ]
    · have w : (childInput HonestOpening.Tree.firstIndex t).length = tape₁.spec.inputWidth :=
        (congrArg List.length in₁).trans lenP
      change tape₁.spec.validRecord p.record = true at okP
      have recursive (i : Fin arity) := (hs i).validFirst
      simp [TwoPhaseTape.publicShape, Shape.validFirst, FirstTree.ofTree, parent, okP, recursive]
      simpa [childInput] using w
    · have w : (childInput HonestOpening.Tree.secondIndex t).length = tape₂.spec.inputWidth :=
        (congrArg List.length in₂).trans lenQ
      change tape₂.spec.validRecord q.record = true at okQ
      have recursive (i : Fin arity) := (hs i).validSecond
      simp [TwoPhaseTape.publicShape, Shape.validSecond, parent, okQ, w, recursive]

/-- Authentic scheduled executions produce the same verified first and
second disclosure, with no assumed tree-level validity certificate. -/
theorem assemble_replay (H : Primitives) (P : NodePrimitives H) (T : TwoPhaseTape)
    {first second : List Done} {wire₁ wire₂ : Transcript}
    (a : Authentic (T.firstTree H.image).firstOrder [] wire₁ first)
    (b : Authentic T.secondTree.postorder [] wire₂ second)
    (qa : wellFormed [] (T.firstTree H.image).firstOrder)
    (qb : wellFormed [] T.secondTree.postorder) :
    ∃ t p q, Assembled H T first second t p q :=
  assemble H T first second (a.verifiedJobs P qa) (b.verifiedJobs P qb)

private theorem replies_length (rows : RowTape) (jobs : List Job) : (replies rows jobs).length = rounds jobs := by
  unfold replies rounds
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  have size := congrArg List.length (exchanges_replies 0 (rows j.id j.spec) (fun _ => false))
  simpa [List.length_map, exchanges_length, NodeSpec.rounds] using size.symm

private theorem replay_length (rows : RowTape) (jobs : List Job) {wire : Transcript} {log : List Done}
    (h : replay rows jobs [] = some (wire,log)) : wire.length = rounds jobs := by
  have size := congrArg List.length (replay_complete rows jobs [] h).2
  simpa [List.length_map, replies_length] using size

namespace Program

variable {input sender receiver : ℕ} (P : Program input sender receiver) (H : Primitives)

/-- Static local schedule checks. They inspect each job's public input and
output widths, earlier child IDs, public clocks and receiver row placement.
No successfully executed trace or valid opening is a premise. -/
structure Layout (r₁ r₂ : ℕ) : Prop where
  firstJobs : ∀ s, wellFormed [] (P.firstJobs H s)
  secondJobs : ∀ s, wellFormed [] (P.secondJobs s)
  firstClock : ∀ s, rounds (P.firstJobs H s) = r₁
  secondClock : ∀ s, rounds (P.secondJobs s) = r₂
  firstRowTape : ∀ s r, replies (P.rowsFirst r) (P.firstJobs H s) = P.repliesFirst r
  secondRowTape : ∀ s r, replies (P.rowsSecond r) (P.secondJobs s) = P.repliesSecond r
  firstRoot : ∀ s, ((P.tape s).firstTree H.image).rootJob.spec.outputWidth = input+1
  secondRoot : ∀ s, (P.tape s).secondTree.rootJob.spec.outputWidth = input+1

/-- Derive the complete honest execution certificate from the local schedule
checks, including both ordered authentic opening logs and typed roots. -/
theorem validatedReplay_exists {r₁ r₂ : ℕ} (N : NodePrimitives H) (L : P.Layout H r₁ r₂)
    (s : Bits sender) (r : Bits receiver) : ∃ A : P.HonestReplay H r₁ r₂ s r,
    (P.tape s).publicShape.validFirst (FirstTree.ofTree A.opened) = true ∧
    (P.tape s).publicShape.validSecond A.opened = true := by
  obtain ⟨wire₁, log₁, replay₁, _⟩ := replay_total (P.rowsFirst r) _ [] (L.firstJobs s)
  obtain ⟨wire₂, log₂, replay₂, _⟩ := replay_total (P.rowsSecond r) _ [] (L.secondJobs s)
  have auth₁ := replay_authentic (P.rowsFirst r) _ [] replay₁
  have auth₂ := replay_authentic (P.rowsSecond r) _ [] replay₂
  obtain ⟨t,p,q,built⟩ :=
    assemble_replay H N (P.tape s) auth₁ auth₂ (L.firstJobs s) (L.secondJobs s)
  have pw := built.firstWidth.trans (L.firstRoot s)
  have qw := built.secondWidth.trans (L.secondRoot s)
  have pbit : ∃ v, decodeBits (input+1) p.record.index = some v := by simp [decodeBits, pw]
  have qbit : ∃ v, decodeBits (input+1) q.record.index = some v := by simp [decodeBits, qw]
  obtain ⟨x,hx⟩ := pbit
  obtain ⟨y,hy⟩ := qbit
  have xWord := decodeBits_word hx
  have yWord := decodeBits_word hy
  have records₁ : log₁.map Done.record = FirstTree.records (FirstTree.ofTree t) := by
    have fromLog := auth₁.records_exact (L.firstJobs s)
    have fromTree : (P.firstJobs H s).mapM (readRecord log₁) = some (FirstTree.records (FirstTree.ofTree t)) := by
      unfold firstJobs Tree.firstOrder FirstTree.records
      rw [List.mapM_append, built.firstSources, built.firstParents]
      rfl
    exact Option.some.inj (fromLog.symm.trans fromTree)
  have records₂ : log₂.map Done.record = secondRecords t :=
    Option.some.inj ((auth₂.records_exact (L.secondJobs s)).symm.trans built.secondRecords)
  refine ⟨⟨wire₁,log₁,wire₂,log₂,t,x,y,replay₁,replay₂,
    (replay_length _ _ replay₁).trans (L.firstClock s), (replay_length _ _ replay₂).trans (L.secondClock s),
    L.firstRowTape s r, L.secondRowTape s r, records₁, records₂, built.firstOpening, built.secondOpening,
    ?_, ?_, built.firstIndex.symm.trans xWord, built.secondIndex.symm.trans yWord, built.equations, built.images⟩,
    built.validFirst,built.validSecond⟩
  · change (findNode log₁ ((P.tape s).firstTree H.image).id).map _ = _
    rw [built.firstRoot]
    exact congrArg some xWord
  · change (findNode log₂ (P.tape s).secondTree.id).map _ = _
    rw [built.secondRoot]
    exact congrArg some yWord

theorem honestReplay_exists {r₁ r₂ : ℕ} (N : NodePrimitives H) (L : P.Layout H r₁ r₂)
    (s : Bits sender) (r : Bits receiver) : Nonempty (P.HonestReplay H r₁ r₂ s r) :=
  ⟨(validatedReplay_exists P H N L s r).choose⟩

/-- Native tree code built using only the local checked schedule and the
public primitives' interpretation of a native node. -/
noncomputable def treeCode_ofLayout {r₁ r₂ : ℕ} (N : NodePrimitives H) (L : P.Layout H r₁ r₂) :
    TwoPhaseCommitment.TreeCode H input r₁ r₂ sender receiver :=
  P.compiledTreeCode H (fun s r => Classical.choice (honestReplay_exists P H N L s r))

end Program

section GuardedCode

open TwoPhaseCommitment (TreeCode CopySetup)

variable {H : Primitives} {input r₁ r₂ sender receiver : ℕ}

/-- Reject malformed shapes at the public wire comparison. The rejected
wire is deliberately longer than any candidate prefix for this phase. -/
def guardedWire (rounds : ℕ) (ok : Bool) (wire : Transcript) : Transcript :=
  if ok then wire else List.replicate (rounds+1) ([],[])

theorem guardedWire_checked {rounds : ℕ} {ok : Bool} {wire observed : Transcript}
    (len : observed.length ≤ rounds) (same : guardedWire rounds ok wire = observed) : ok = true := by
  cases ok
  · have eq := congrArg List.length same
    simp [guardedWire] at eq
    omega
  · rfl

/-- Exact serializer roundtrips remain available on raw trees. The actual
verifier checks the public schedule before accepting the serializer output. -/
def guardShape (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape)
    (hf : ∀ s r, F.validFirst (FirstTree.ofTree (T.honest s r).tree) = true)
    (hs : ∀ s r, F.validSecond (T.honest s r).tree = true) : TreeCode H input r₁ r₂ sender receiver where
  First := T.First
  firstSend := T.firstSend
  firstReply := T.firstReply
  firstPrivate := T.firstPrivate
  firstOpen := T.firstOpen
  firstFromTree := T.firstFromTree
  firstProof := T.firstProof
  firstProjection := T.firstProjection
  firstRoot := T.firstRoot
  firstWire f := guardedWire r₁ (F.validFirst f) (T.firstWire f)
  firstEncode := T.firstEncode
  firstDecode := T.firstDecode
  firstCodec := T.firstCodec
  secondSend := T.secondSend
  secondReply := T.secondReply
  secondPrivate := T.secondPrivate
  secondOpen := T.secondOpen
  secondWire t := guardedWire r₂ (F.validSecond t) (T.secondWire t)
  secondEncode := T.secondEncode
  secondDecode := T.secondDecode
  secondCodec := T.secondCodec
  honest := T.honest
  honestFirst s r := by
    simpa only [T.firstProjection, hf s r, guardedWire, ite_true] using T.honestFirst s r
  honestSecond s r := by
    simpa only [hs s r, guardedWire, ite_true] using T.honestSecond s r

theorem TreeCode.checkedFirst_shape (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape)
    (hf hs) (S : CopySetup H input) {t : Transcript} {head : CopySetup.Header input S.keyWidth}
    {w : Message} {σ : Bits (input+1)} {f : T.First}
    (accepted : S.checkedFirst (guardShape T F hf hs) t head w = some (σ,f)) :
    F.validFirst (T.firstProof f) = true := by
  have wire := (S.checkedFirst_fields (guardShape T F hf hs) accepted).1
  change guardedWire r₁ (F.validFirst (T.firstProof f)) (T.firstWire (T.firstProof f)) = _ at wire
  apply guardedWire_checked _ wire
  simp [CopySetup.firstPart]

theorem TreeCode.checkedSecond_shape (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape)
    (hf hs) (S : CopySetup H input) {t : Transcript} {w : Message} {b : Bool} {key digest : Message}
    {σ d₁ d₂ p₁ p₂ : Bits (input+1)} {tree : HonestOpening.Tree}
    (accepted : (S.copyCode (guardShape T F hf hs)).decode t w =
      some (.branch2 b key σ d₁ d₂ p₁ p₂ digest tree)) : F.validSecond tree = true := by
  have wire := (S.decoded_branch2 (guardShape T F hf hs) accepted).2.1
  change guardedWire r₂ (F.validSecond tree) (T.secondWire tree) = _ at wire
  apply guardedWire_checked _ wire
  simp [CopySetup.secondPart]

/-- An accepted branch-two opening certifies both public shape checks,
including the first tree supplied at the original checked opening. -/
theorem TreeCode.checkedBranch2_shape (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape)
    (hf hs) (S : CopySetup H input) {t : Transcript} {w : Message} {b : Bool} {key digest : Message}
    {σ d₁ d₂ p₁ p₂ : Bits (input+1)} {tree : HonestOpening.Tree}
    (accepted : (S.copyCode (guardShape T F hf hs)).decode t w =
      some (.branch2 b key σ d₁ d₂ p₁ p₂ digest tree)) :
    F.validFirst (FirstTree.ofTree tree) = true ∧ F.validSecond tree = true := by
  refine ⟨?_, TreeCode.checkedSecond_shape T F hf hs S accepted⟩
  obtain ⟨f, recorded, hfTree⟩ := (S.decoded_branch2 (guardShape T F hf hs) accepted).1
  have wire := (S.recordedFirst_fields (guardShape T F hf hs) recorded).choose_spec.2.2.1
  change guardedWire r₁ (F.validFirst (T.firstProof f)) (T.firstWire (T.firstProof f)) = _ at wire
  change T.firstProof f = FirstTree.ofTree tree at hfTree
  rw [← hfTree]
  apply guardedWire_checked _ wire
  simp [CopySetup.firstPart]

/-- The native code with actual public-shape rejection in both openings.
Honest shape validity is derived from the native local executions. -/
noncomputable def Program.checkedTreeCode (P : Program input sender receiver) (F : Shape)
    (N : NodePrimitives H) (L : P.Layout H r₁ r₂)
    (shape : ∀ s, (P.tape s).publicShape = F) : TreeCode H input r₁ r₂ sender receiver := by
  let cert (s : Bits sender) (r : Bits receiver) := (P.validatedReplay_exists H N L s r).choose
  let T := P.compiledTreeCode H cert
  refine guardShape T F ?_ ?_
  · intro s r
    rw [← shape s]
    exact (P.validatedReplay_exists H N L s r).choose_spec.1
  · intro s r
    rw [← shape s]
    exact (P.validatedReplay_exists H N L s r).choose_spec.2

end GuardedCode

end OwfCommit.NativeHonestTree
