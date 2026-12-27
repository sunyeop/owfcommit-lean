import OwfCommit.Trees.NativeTreeAuthenticity

/-! Public source and parent schedule validity from the numerical node widths. -/

namespace OwfCommit.NativeHonestTree

open ClassicalInteraction

def WidthLog.extend (p : WidthLog) (jobs : List Job) : WidthLog := p ++ jobs.map Job.publicWidth
def WidthLog.ids (p : WidthLog) : List ℕ := p.map Prod.fst

private theorem extend_assoc (p : WidthLog) (jobs tail : List Job) :
    (p.extend jobs).extend tail = p.extend (jobs ++ tail) := by
  simp [WidthLog.extend, List.append_assoc]

private theorem extend_nodup_left (p : WidthLog) (jobs tail : List Job)
    (h : (p.extend (jobs ++ tail)).ids.Nodup) : (p.extend jobs).ids.Nodup := by
  rw [← extend_assoc] at h
  exact (List.nodup_append.mp (by simpa [WidthLog.ids, WidthLog.extend] using h)).1

private theorem wellFormed_append (p : WidthLog) (jobs tail : List Job) :
    wellFormed p (jobs ++ tail) ↔ wellFormed p jobs ∧ wellFormed (p.extend jobs) tail := by
  induction jobs generalizing p with
  | nil => simp [wellFormed, WidthLog.extend]
  | cons j jobs ih =>
    change (_ ∧ _ ∧ wellFormed (p ++ [j.publicWidth]) (jobs ++ tail)) ↔ _
    rw [ih]
    change (_ ∧ _ ∧ wellFormed (p ++ [j.publicWidth]) jobs ∧
      wellFormed ((p ++ [j.publicWidth]).extend jobs) tail) ↔
      (_ ∧ _ ∧ wellFormed (p ++ [j.publicWidth]) jobs) ∧ wellFormed (p.extend (j :: jobs)) tail
    have eq : (p ++ [j.publicWidth]).extend jobs = p.extend (j :: jobs) := by
      simp [WidthLog.extend, List.append_assoc]
    rw [eq]
    tauto

private theorem wellFormed_blocks (ready : WidthLog → Prop)
    (grows : ∀ p js, ready p → ready (p.extend js)) (blocks : List (List Job)) (p : WidthLog)
    (legal : ∀ jobBlock ∈ blocks, ∀ q, ready q → (q.extend jobBlock).ids.Nodup → wellFormed q jobBlock)
    (hp : ready p) (unique : (p.extend blocks.flatten).ids.Nodup) : wellFormed p blocks.flatten := by
  induction blocks generalizing p with
  | nil => exact trivial
  | cons jobs blocks ih =>
    rw [List.flatten_cons] at unique ⊢
    apply (wellFormed_append p jobs blocks.flatten).2
    refine ⟨legal jobs (by simp) p hp (extend_nodup_left p jobs blocks.flatten unique), ?_⟩
    apply ih (p.extend jobs) (fun b hb => legal b (List.mem_cons_of_mem _ hb)) (grows _ _ hp)
    simpa only [extend_assoc] using unique

private theorem find_width_of_mem (p : WidthLog) (unique : p.ids.Nodup) (d : ℕ × ℕ) (hm : d ∈ p) :
    p.find? (fun e => e.1 == d.1) = some d := by
  induction p with
  | nil => contradiction
  | cons e p ih =>
    simp only [WidthLog.ids, List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have diff : e.1 ≠ d.1 := by
        intro eq
        exact unique.1 (eq.symm ▸ List.mem_map.mpr ⟨d, hm, rfl⟩)
      simp [diff, ih unique.2 hm]

private theorem find_width_fresh (p : WidthLog) (j : Job) (unique : (p.extend [j]).ids.Nodup) :
    (p.find? (fun d => d.1 == j.id)).isNone := by
  have neq : ∀ d ∈ p, d.1 ≠ j.id := by
    have h := List.nodup_append.mp (show (p.ids ++ [j.id]).Nodup by
      simpa [WidthLog.ids, WidthLog.extend, Job.publicWidth] using unique)
    exact fun d hd => h.2.2 _ (List.mem_map.mpr ⟨d,hd,rfl⟩) _ (by simp)
  have noneEq : p.find? (fun d => d.1 == j.id) = none := by
    apply List.find?_eq_none.mpr
    intro d hd hit
    exact neq d hd (beq_iff_eq.mp hit)
  exact show (p.find? (fun d => d.1 == j.id)).isNone = true by simp [noneEq]

private theorem mapM_ofFn_some {A B : Type} {n : ℕ} (f : A → Option B) (x : Fin n → A) (y : Fin n → B)
    (eq : ∀ i, f (x i) = some (y i)) : (List.ofFn x).mapM f = some (List.ofFn y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.ofFn_succ, List.mapM_cons, eq, ih (fun i => x i.succ) (fun i => y i.succ) (fun i => eq i.succ)]

private theorem parentInput_width {n : ℕ} (cl : Fin n → Job) (p : WidthLog) (unique : p.ids.Nodup)
    (present : ∀ i, (cl i).publicWidth ∈ p) :
    (Input.children (List.ofFn fun i => (cl i).id)).width p =
      some ((List.ofFn fun i => (cl i).spec.outputWidth).sum) := by
  change ((List.ofFn fun i => (cl i).id).mapM
    (fun key => (p.find? (fun d => d.1 == key)).map Prod.snd)).map List.sum = _
  have hit (i : Fin n) : (p.find? (fun e => e.1 == (cl i).id)).map Prod.snd =
      some (cl i).spec.outputWidth := by
    simpa [Job.publicWidth] using congrArg (Option.map Prod.snd)
      (find_width_of_mem p unique (cl i).publicWidth (present i))
  rw [mapM_ofFn_some (fun key => (p.find? (fun e => e.1 == key)).map Prod.snd)
    (fun i => (cl i).id) (fun i => (cl i).spec.outputWidth) hit]
  rfl

/-- Genuine numerical agreement for every leaf and parent in the public
shape. Parent inputs concatenate exactly their direct children in order. -/
def Tree.localWidths : Tree → Prop
  | .leaf j => ∃ v, j.input = .source v ∧ v.length = j.spec.inputWidth
  | .parent j ar ch =>
    j.input = .children (List.ofFn fun i : Fin ar => (ch i).id) ∧
    (List.ofFn fun i : Fin ar => (ch i).rootJob.spec.outputWidth).sum = j.spec.inputWidth ∧
    ∀ i, (ch i).localWidths

private theorem Tree.root_id (T : Tree) : T.rootJob.id = T.id := by cases T <;> rfl

private theorem Tree.root_in_post (T : Tree) : T.rootJob ∈ T.postorder := by
  cases T <;> simp [Tree.rootJob, Tree.postorder]

private theorem mem_block {n : ℕ} {f : Fin n → List Job} (i : Fin n) {j : Job} (h : j ∈ f i) :
    j ∈ (List.ofFn f).flatten := List.mem_flatten.mpr ⟨f i, List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

/-- Second phase: the job list is depth-first postorder. Every child root is
already in the exact earlier log when a parent reads its input. -/
theorem Tree.postorder_wellFormed (T : Tree) (ok : T.localWidths) (p : WidthLog)
    (unique : (p.extend T.postorder).ids.Nodup) : wellFormed p T.postorder := by
  induction T generalizing p with
  | leaf j =>
    obtain ⟨v, form, width⟩ := ok
    refine ⟨?_, find_width_fresh p j unique, trivial⟩
    simp [form, Input.width, width]
  | parent j ar ch ih =>
    let blocks := List.ofFn fun i : Fin ar => (ch i).postorder
    change (p.extend (blocks.flatten ++ [j])).ids.Nodup at unique
    obtain ⟨form, width, kids⟩ := ok
    have blockOK : wellFormed p blocks.flatten := by
      apply wellFormed_blocks (fun _ => True) (fun _ _ h => h) blocks p _ trivial
        (extend_nodup_left p blocks.flatten [j] unique)
      intro block member q _ uniq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      exact ih i (kids i) q uniq
    let now := p.extend blocks.flatten
    have uniqueNow : now.ids.Nodup := extend_nodup_left p blocks.flatten [j] unique
    have uniqTop : (now.extend [j]).ids.Nodup := by simpa only [now, extend_assoc] using unique
    have prereq (i : Fin ar) : (ch i).rootJob.publicWidth ∈ now := by
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_block i (Tree.root_in_post (ch i)),rfl⟩)
    have read : j.input.width now = some j.spec.inputWidth := by
      rw [form, ← width]
      simpa only [Tree.root_id] using parentInput_width (fun i => (ch i).rootJob) now uniqueNow prereq
    exact (wellFormed_append p blocks.flatten [j]).2 ⟨blockOK, read, find_width_fresh now j uniqTop, trivial⟩

private theorem sources_formed (l : List Job) (sourceWidth : ∀ j ∈ l,
    ∃ v, j.input = .source v ∧ v.length = j.spec.inputWidth) (p : WidthLog)
    (unique : (p.extend l).ids.Nodup) : wellFormed p l := by
  induction l generalizing p with
  | nil => exact trivial
  | cons j l ih =>
    obtain ⟨w,hw,hl⟩ := sourceWidth j (List.mem_cons_self)
    have eq : (p ++ [j.publicWidth]).extend l = p.extend (j :: l) := by
      simp [WidthLog.extend, List.append_assoc]
    have top : (p.extend [j]).ids.Nodup := extend_nodup_left p [j] l unique
    refine ⟨by simp [hw, hl, Input.width], find_width_fresh p j top, ?_⟩
    exact ih (fun k hk => sourceWidth k (List.mem_cons_of_mem _ hk)) _ (by simpa only [eq] using unique)

private theorem Tree.source_widths (T : Tree) (ok : T.localWidths) : ∀ j ∈ T.sources,
    ∃ v, j.input = .source v ∧ v.length = j.spec.inputWidth := by
  induction T with
  | leaf j =>
    intro i hi
    have same : i = j := List.mem_singleton.mp hi
    subst i
    exact ok
  | parent j ar ch ih =>
    intro k hk
    obtain ⟨block, blockOK, inBlock⟩ := List.mem_flatten.mp hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp blockOK
    exact ih i (ok.2.2 i) _ inBlock

private theorem root_in_source_or_parent (T : Tree) : T.rootJob ∈ T.sources ∨ T.rootJob ∈ T.parents := by
  cases T <;> simp [Tree.rootJob, Tree.sources, Tree.parents]

private theorem Tree.parents_formed (T : Tree) (ok : T.localWidths) (p : WidthLog)
    (known : ∀ j ∈ T.sources, j.publicWidth ∈ p) (unique : (p.extend T.parents).ids.Nodup) :
    wellFormed p T.parents := by
  induction T generalizing p with
  | leaf => exact trivial
  | parent j ar ch ih =>
    let whole : Tree := .parent j ar ch
    let blocks := List.ofFn fun i : Fin ar => (ch i).parents
    let ready (log : WidthLog) := ∀ k ∈ whole.sources, k.publicWidth ∈ log
    change (p.extend (blocks.flatten ++ [j])).ids.Nodup at unique
    obtain ⟨form, width, kids⟩ := ok
    have blockOK : wellFormed p blocks.flatten := by
      apply wellFormed_blocks ready (fun q ks h k hk => List.mem_append_left _ (h k hk)) blocks p _ known
        (extend_nodup_left p blocks.flatten [j] unique)
      intro block member q h uniq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      exact ih i (kids i) q (fun k hk => h k (mem_block i hk)) uniq
    let now := p.extend blocks.flatten
    have uniqNow : now.ids.Nodup := extend_nodup_left p blocks.flatten [j] unique
    have uniqTop : (now.extend [j]).ids.Nodup := by simpa only [now, extend_assoc] using unique
    have prereq (i : Fin ar) : (ch i).rootJob.publicWidth ∈ now := by
      rcases root_in_source_or_parent (ch i) with hs | hp
      · exact List.mem_append_left _ (known _ (mem_block i hs))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_block i hp,rfl⟩)
    have read : j.input.width now = some j.spec.inputWidth := by
      rw [form, ← width]
      simpa only [Tree.root_id] using parentInput_width (fun i => (ch i).rootJob) now uniqNow prereq
    exact (wellFormed_append p blocks.flatten [j]).2 ⟨blockOK, read, find_width_fresh now j uniqTop, trivial⟩

/-- First phase: all source records are available before running any parent.
The parent blocks use postorder, with the previously sampled source entries
retained in the original width log. -/
theorem Tree.firstOrder_wellFormed (T : Tree) (ok : T.localWidths) (p : WidthLog)
    (unique : (p.extend T.firstOrder).ids.Nodup) : wellFormed p T.firstOrder := by
  change (p.extend (T.sources ++ T.parents)).ids.Nodup at unique
  apply (wellFormed_append p T.sources T.parents).2
  refine ⟨sources_formed T.sources (T.source_widths ok) p (extend_nodup_left p _ _ unique), ?_⟩
  exact T.parents_formed ok _ (fun j hj => List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
    (by simpa only [extend_assoc] using unique)

end OwfCommit.NativeHonestTree
