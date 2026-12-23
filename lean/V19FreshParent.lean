import V19SourceGuessEffect
import V19RootCoverage

/-! Split the selected first-phase receiver tape at the native source
boundary, using the source and parent job order of the actual reader. -/
namespace OwfCommit.V19FreshParent

open NativeTape.Reader NativeHonestTree NativeTreeProtocol V19Parameters InteractiveHashing
open TwoPhaseCommitment V19FutureTape V19KeyInjection V19PublicKey V19PrivateStopping
open scoped Classical

noncomputable section

private abbrev width (jobs : Jobs) := (table jobs).width

theorem table_width_append (a b : Jobs) : width (a ++ b) = width a + width b := by
  induction a with
  | nil => change width b = 0 + width b; omega
  | cons j a ih =>
    rcases j with ⟨id,N⟩
    change (rowTape N.challenges N.outputWidth).width + width (a++b) =
      (rowTape N.challenges N.outputWidth).width + width a + width b
    rw [ih,Nat.add_assoc]

private def AgreeBefore {r : ℕ} (k : ℕ) (u v : Bits r) : Prop := ∀ j : Fin r, j.val < k → u j = v j

private theorem table_source (a b : Jobs) (u v : Bits (width (a++b)))
    (eq : AgreeBefore (width a) u v) {id : ℕ} {N : NodeSpec} (mem : (id,N) ∈ a) :
    (table (a++b)).read u id N = (table (a++b)).read v id N := by
  induction a generalizing id N with
  | nil => simp at mem
  | cons head a ih =>
    rcases head with ⟨h,M⟩
    let w := (rowTape M.challenges M.outputWidth).width
    let eu := splitTape w (width (a++b)) u
    let ev := splitTape w (width (a++b)) v
    have left : eu.1 = ev.1 := by
      funext j
      exact eq (Fin.castAdd (width (a++b)) j) (by
        change j.val < w + width a
        exact j.isLt.trans_le (Nat.le_add_right _ _))
    have right : AgreeBefore (width a) eu.2 ev.2 := by
      intro j lt
      apply eq (Fin.natAdd w j)
      change w + j.val < w + width a
      omega
    change insertRows h M ((rowTape M.challenges M.outputWidth).read eu.1) ((table (a++b)).read eu.2) id N =
      insertRows h M ((rowTape M.challenges M.outputWidth).read ev.1) ((table (a++b)).read ev.2) id N
    rw [left]
    by_cases matched : id = h ∧ M.challenges = N.challenges ∧ M.outputWidth = N.outputWidth
    · simp only [insertRows,dite_eq_left matched]
    · simp only [insertRows,dite_eq_right matched]
      rcases List.mem_cons.mp mem with same | tail
      · cases same
        exact (matched ⟨rfl,rfl,rfl⟩).elim
      · exact ih eu.2 ev.2 right tail

private theorem table_parent (a b : Jobs) (u v : Bits (width (a++b)))
    (eq : V19PastCoins.agreeFrom (width a) u v) {id : ℕ} {N : NodeSpec}
    (off : id ∉ a.map Prod.fst) :
    (table (a++b)).read u id N = (table (a++b)).read v id N := by
  induction a with
  | nil =>
    have same : u = v := funext fun j => eq j (Nat.zero_le _)
    rw [same]
  | cons head a ih =>
    rcases head with ⟨h,M⟩
    let w := (rowTape M.challenges M.outputWidth).width
    let eu := splitTape w (width (a++b)) u
    let ev := splitTape w (width (a++b)) v
    have front : id ≠ h := fun same => off (List.mem_cons.mpr (.inl same))
    have tail : id ∉ a.map Prod.fst := fun mem => off (List.mem_cons_of_mem _ mem)
    have right : V19PastCoins.agreeFrom (width a) eu.2 ev.2 := by
      intro j ge
      apply eq (Fin.natAdd w j)
      change w + width a ≤ w + j.val
      omega
    change insertRows h M ((rowTape M.challenges M.outputWidth).read eu.1) ((table (a++b)).read eu.2) id N =
      insertRows h M ((rowTape M.challenges M.outputWidth).read ev.1) ((table (a++b)).read ev.2) id N
    simp only [insertRows,front,false_and,dite_false]
    exact ih eu.2 ev.2 right tail

private theorem rowReplies_length {m k : ℕ} (u : Rows m k) (j : ℕ) : (rowReplies j u).length = 2*m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rcases u with ⟨head,tail⟩
    simp only [rowReplies,List.length_cons,ih]
    omega

private theorem repliesTo_length (r : RowTape) (jobs : Jobs) : (repliesTo r jobs).length = clock jobs := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih =>
    rcases j with ⟨id,N⟩
    simp only [repliesTo,List.flatMap_cons,List.length_append,clock,List.map_cons,List.sum_cons,NodeSpec.rounds,
      rowReplies_length]
    exact congrArg (fun k => 2*N.challenges + k) ih

private theorem formed_ids (log : WidthLog) (jobs : List Job) (legal : wellFormed log jobs) :
    (jobs.map Job.id).Nodup ∧ ∀ k ∈ jobs.map Job.id, k ∉ log.map Prod.fst := by
  induction jobs generalizing log with
  | nil => simp
  | cons j jobs ih =>
    have next := ih (log++[j.publicWidth]) legal.2.2
    have next_disj (k) (inTail : k ∈ jobs.map Job.id) : k ∉ (log++[j.publicWidth]).map Prod.fst := next.2 k inTail
    have fresh : j.id ∉ log.map Prod.fst := by
      intro seen
      obtain ⟨record,inLog,same⟩ := List.mem_map.mp seen
      have no := List.find?_eq_none.mp (Option.isNone_iff_eq_none.mp legal.2.1) record inLog
      simp [same] at no
    constructor
    · rw [List.map_cons,List.nodup_cons]
      exact ⟨fun here => next_disj _ here (by simp [Job.publicWidth]),next.1⟩
    · intro k seen
      rcases List.mem_cons.mp seen with eq | tail
      · exact eq ▸ fresh
      · exact fun mem => next_disj _ tail (List.mem_map.mpr (by
          obtain ⟨z,inLog,same⟩ := List.mem_map.mp mem
          exact ⟨z,List.mem_append_left _ inLog,same⟩))

private theorem shape_jobs (s : Shape) (u : ℕ) :
    publicJobs (shapeTree false u s).sources = firstSources s ∧
      publicJobs (shapeTree false u s).parents = firstParents s := by
  induction s with
  | source => exact ⟨rfl,rfl⟩
  | parent id p q ar kids ih =>
    constructor
    · simp only [shapeTree,Tree.join,Tree.sources,firstSources,publicJobs,List.map_flatten,List.map_ofFn,Function.comp_def]
      congr 2
      funext j
      exact (ih j).1
    · simp only [shapeTree,Tree.join,Tree.parents,firstParents,publicJobs,List.map_append,List.map_flatten,List.map_ofFn,
        Function.comp_def,List.map_cons,List.map_nil]
      congr 2
      exact congrArg List.ofFn (funext fun j => (ih j).2)

private theorem native_jobs_disjoint {n d pred : ℕ} (θ : Grid n (pred+1)) (normal : output n 0 < n) :
    let s := tree d θ normal (Nat.zero_lt_succ _)
    List.Disjoint ((firstSources s).map Prod.fst) ((firstParents s).map Prod.fst) := by
  let s := tree d θ normal (Nat.zero_lt_succ _)
  let T := shapeTree false (inputWidth n d) s
  have good : wellFormed [] T.firstOrder := (grid_wellFormed θ normal (Nat.zero_lt_succ _)).1
  have ids := (formed_ids [] T.firstOrder good).1
  have eq (x : List Job) : (publicJobs x).map Prod.fst = x.map Job.id := by
    simp [publicJobs,List.map_map,Function.comp_def]
  change ((T.sources++T.parents).map Job.id).Nodup at ids
  rw [List.map_append,← eq,← eq,(shape_jobs s _).1,(shape_jobs s _).2] at ids
  exact List.disjoint_left.mpr fun k l r => (List.nodup_append.mp ids).2.2 k l k r rfl

private theorem repliesTo_congr (jobs : Jobs) (u v : RowTape)
    (same : ∀ j : ℕ × NodeSpec, j ∈ jobs → u j.1 j.2 = v j.1 j.2) :
    repliesTo u jobs = repliesTo v jobs := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    unfold repliesTo
    simp only [List.flatMap_cons]
    change rowReplies 0 (u j.1 j.2) ++ repliesTo u js = rowReplies 0 (v j.1 j.2) ++ repliesTo v js
    rw [same j List.mem_cons_self,ih (fun k mem => same k (List.mem_cons_of_mem _ mem))]

private def Sliced {H input a b s r : _} (shape : Shape) (T : TreeCode H input a b s r) : Prop :=
  ∀ u v : Bits r, ∀ t : Transcript, ∀ m : Message,
    (if t.length < clock (firstSources shape) then AgreeBefore (width (firstSources shape)) u v
      else V19PastCoins.agreeFrom (width (firstSources shape)) u v) →
    T.firstReply u t m = T.firstReply v t m

private theorem changeClocks {H input a b a' b' s r : _} (shape : Shape) (ha : a = a') (hb : b = b')
    (T : TreeCode H input a b s r) (ok : Sliced shape T) :
    Sliced shape (ha ▸ hb ▸ T : TreeCode H input a' b' s r) := by
  cases ha
  cases hb
  exact ok

private theorem normalCode_sliced {n d pred : ℕ} (f : Bits n → Bits d) (normal : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    Sliced (tree d θ normal (Nat.zero_lt_succ _)) (V19Grid.normalCode f normal target mask θ) := by
  unfold V19Grid.normalCode
  apply changeClocks
  intro u v t m same
  let s := tree d θ normal (Nat.zero_lt_succ _)
  let leaf := firstSources s
  let parent := firstParents s
  let right := width (secondOrder s)
  let fits := (V19Grid.clock_width_agreement (d := d) θ (V19Grid.firstVariant normal) normal (Nat.zero_lt_succ _)).2.2.le
  let cutTape := fun x => (splitTape (width (leaf++parent)) right (V19Grid.prefixBits fits x)).1
  let rows := fun x => (table (leaf++parent)).read (cutTape x)
  change (if t.length < clock leaf then AgreeBefore (width leaf) u v
    else V19PastCoins.agreeFrom (width leaf) u v) at same
  change fixedReply (repliesTo (rows u) (leaf++parent)) t m = fixedReply (repliesTo (rows v) (leaf++parent)) t m
  have append (r : RowTape) : repliesTo r (leaf++parent) = repliesTo r leaf ++ repliesTo r parent := by
    simp only [repliesTo,List.flatMap_append]
  simp only [append,fixedReply]
  by_cases early : t.length < clock leaf
  · have eq : AgreeBefore (width leaf) (cutTape u) (cutTape v) := by
      have agree : AgreeBefore (width leaf) u v := by simpa only [ite_eq_left early] using same
      intro j h
      exact agree _ h
    have sameLeaf : repliesTo (rows u) leaf = repliesTo (rows v) leaf := by
      apply repliesTo_congr
      intro j mem
      exact table_source leaf parent (cutTape u) (cutTape v) eq mem
    rw [List.getElem?_append_left (by rw [repliesTo_length]; exact early),
      List.getElem?_append_left (by rw [repliesTo_length]; exact early),sameLeaf]
  · have eq : V19PastCoins.agreeFrom (width leaf) (cutTape u) (cutTape v) := by
      have agree : V19PastCoins.agreeFrom (width leaf) u v := by simpa only [ite_eq_right early] using same
      intro j h
      exact agree _ h
    have sameParent : repliesTo (rows u) parent = repliesTo (rows v) parent := by
      apply repliesTo_congr
      intro j mem
      apply table_parent leaf parent (cutTape u) (cutTape v) eq
      intro both
      exact (List.disjoint_left.mp (native_jobs_disjoint (d := d) θ normal)) both (List.mem_map.mpr ⟨j,mem,rfl⟩)
    rw [List.getElem?_append_right (by rw [repliesTo_length]; exact Nat.le_of_not_gt early),
      List.getElem?_append_right (by rw [repliesTo_length]; exact Nat.le_of_not_gt early),
      repliesTo_length,repliesTo_length,sameParent]

section Grid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true)

private abbrev A := V19Grid.schedule K f
variable (i : Fin ((A K f).copies.count n))
private abbrev shape := V19SourceClock.shape K f n normal i
abbrev sourceWidth := width (firstSources (shape K f n normal i))
abbrev firstWidth := V19FutureTape.firstWidth K f n normal i
abbrev parentWidth := width (firstParents (shape K f n normal i))

theorem firstWidth_eq : firstWidth K f n normal i = sourceWidth K f n normal i + parentWidth K f n normal i :=
  table_width_append _ _

theorem sourceWidth_le : sourceWidth K f n normal i ≤ firstWidth K f n normal i := by
  rw [firstWidth_eq]
  exact Nat.le_add_right _ _

private theorem selected_sliced : Sliced (shape K f n normal i)
    ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2) := by
  let h := (V19Grid.normal_iff K f n).mp normal
  exact V19Grid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun θ {_ _ _ _ _ _} T => Sliced (tree (d n) θ h (Nat.zero_lt_succ _)) T)
    (normalCode_sliced (f n) h (K.target n) V19Mask.bitHash)

abbrev EarlierCases := Earlier (A K f) n i → Bits ((A K f).copies.receiverWidth n)
abbrev LeafPast := Bits (sourceWidth K f n normal i) × EarlierCases K f n i
abbrev Parents := Bits (firstWidth K f n normal i - sourceWidth K f n normal i)
abbrev FirstPast := Past (A K f) n i (firstWidth K f n normal i)

theorem parents_size : firstWidth K f n normal i - sourceWidth K f n normal i = parentWidth K f n normal i := by
  rw [firstWidth_eq]
  omega

def layout : FirstPast K f n normal i ≃ LeafPast K f n normal i × Parents K f n normal i where
  toFun x :=
    let p := splitTree (sourceWidth_le K f n normal i) x.1
    ((p.1,x.2),p.2)
  invFun x := ((splitTree (sourceWidth_le K f n normal i)).symm (x.1.1,x.2),x.1.2)
  left_inv x := by simp
  right_inv x := by simp

def blankParents : Parents K f n normal i := fun _ => false
def blankLeaves : LeafPast K f n normal i := (fun _ => false,fun _ _ => false)

def tape (leaf : LeafPast K f n normal i) (parent : Parents K f n normal i) : Tape (A K f) n :=
  join (A K f) n i (firstWidth_le K f n normal i) true ((layout K f n normal i).symm (leaf,parent))
    (blankFuture (A K f) n i (firstWidth K f n normal i))

private def treeTape (tape : Tape (A K f) n) : Bits ((A K f).treeReceiver n) :=
  ((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n tape i)

private theorem split_tape (leaf : LeafPast K f n normal i) (parent : Parents K f n normal i) :
    splitTree (firstWidth_le K f n normal i) (treeTape K f n i (tape K f n normal i leaf parent)) =
      ((splitTree (sourceWidth_le K f n normal i)).symm (leaf.1,parent),fun _ => false) :=
  (join_selected (A K f) n i (firstWidth_le K f n normal i) true
    ((layout K f n normal i).symm (leaf,parent)) _).2.2

private theorem left_at {r k : ℕ} (fit : k ≤ r) (u v : Bits r)
    (same : (splitTree fit u).1 = (splitTree fit v).1) : AgreeBefore k u v := by
  intro j lt
  let l : Fin k := ⟨j.val,lt⟩
  have index : Fin.castLE fit l = j := Fin.ext rfl
  simpa only [splitTree_first,index] using congrFun same l

private theorem leaf_coins (leaf : LeafPast K f n normal i) (p q : Parents K f n normal i) :
    AgreeBefore (sourceWidth K f n normal i)
      (treeTape K f n i (tape K f n normal i leaf p)) (treeTape K f n i (tape K f n normal i leaf q)) := by
  let fit := firstWidth_le K f n normal i
  let u := treeTape K f n i (tape K f n normal i leaf p)
  let v := treeTape K f n i (tape K f n normal i leaf q)
  have eq : AgreeBefore (sourceWidth K f n normal i) (splitTree fit u).1 (splitTree fit v).1 := by
    apply left_at (sourceWidth_le K f n normal i)
    change (splitTree _ (splitTree _ (treeTape K f n i (tape K f n normal i leaf p))).1).1 = _
    rw [split_tape,split_tape]
    exact congrArg Prod.fst ((splitTree (sourceWidth_le K f n normal i)).apply_symm_apply (leaf.1,p)) |>.trans
      (congrArg Prod.fst ((splitTree (sourceWidth_le K f n normal i)).apply_symm_apply (leaf.1,q))).symm
  intro j lt
  let l : Fin (firstWidth K f n normal i) := ⟨j.val,lt.trans_le (sourceWidth_le K f n normal i)⟩
  have idx : Fin.castLE fit l = j := Fin.ext rfl
  simpa only [splitTree_first,idx] using eq l lt

private theorem parent_coins (x y : LeafPast K f n normal i) (parent : Parents K f n normal i) :
    V19PastCoins.agreeFrom (sourceWidth K f n normal i)
      (treeTape K f n i (tape K f n normal i x parent)) (treeTape K f n i (tape K f n normal i y parent)) := by
  let fit := firstWidth_le K f n normal i
  let u := treeTape K f n i (tape K f n normal i x parent)
  let v := treeTape K f n i (tape K f n normal i y parent)
  have eq : V19PastCoins.agreeFrom (sourceWidth K f n normal i) (splitTree fit u).1 (splitTree fit v).1 := by
    apply splitTree_right_agree (sourceWidth_le K f n normal i)
    change (splitTree _ (splitTree _ (treeTape K f n i (tape K f n normal i x parent))).1).2 = _
    rw [split_tape,split_tape]
    simp only [Equiv.apply_symm_apply]
  intro j ge
  by_cases inside : j.val < firstWidth K f n normal i
  · let l : Fin (firstWidth K f n normal i) := ⟨j.val,inside⟩
    have idx : Fin.castLE fit l = j := Fin.ext rfl
    simpa only [splitTree_first,idx] using eq l ge
  · apply splitTree_right_agree fit u v _ j (Nat.le_of_not_gt inside)
    exact (congrArg Prod.snd (split_tape K f n normal i x parent)).trans
      (congrArg Prod.snd (split_tape K f n normal i y parent)).symm

abbrev sourceCut := V19SourceClock.boundary K f n normal i
abbrev maskCut := V19PreKeyExecution.boundary (A K f) n i

variable (R : PublicStop.Rule)

private theorem reply_selected (x y : Tape (A K f) n) (t : Transcript) (m : Message)
    (start : i.val * (A K f).copies.span n ≤ t.length) (early : t.length < maskCut K f n i)
    (agree : if t.length < sourceCut K f n normal i then
      AgreeBefore (sourceWidth K f n normal i) (treeTape K f n i x) (treeTape K f n i y)
      else V19PastCoins.agreeFrom (sourceWidth K f n normal i) (treeTape K f n i x) (treeTape K f n i y)) :
    wire (A K f) n R x t m = wire (A K f) n R y t m := by
  let S := A K f
  let begin := i.val*S.copies.span n
  change begin ≤ t.length at start
  let pre := t.take begin
  let localWire := t.drop begin
  have plen : pre.length = begin := by rw [List.length_take,Nat.min_eq_left start]
  have llen : localWire.length = t.length - begin := List.length_drop ..
  have localEarly : localWire.length < S.firstRounds n := by
    rw [llen]
    change t.length < begin+S.firstRounds n at early
    omega
  have before : localWire.length < S.copies.span n := by
    have h := localEarly
    change localWire.length < S.firstRounds n+3+S.secondRounds n+1
    omega
  have atSource : localWire.length < clock (firstSources (shape K f n normal i)) ↔
      t.length < sourceCut K f n normal i := by
    rw [llen]
    change _ ↔ t.length < begin + clock (firstSources (shape K f n normal i))
    omega
  have part := selected_sliced K f n normal i (treeTape K f n i x) (treeTape K f n i y) localWire m
  have applied : ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2).firstReply
        (treeTape K f n i x) localWire m =
      ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2).firstReply
        (treeTape K f n i y) localWire m := by
    apply part
    by_cases earlier : t.length < sourceCut K f n normal i
    · simp only [ite_eq_left (atSource.mpr earlier)]
      simpa only [ite_eq_left earlier] using agree
    · simp only [ite_eq_right (mt atSource.mp earlier)]
      simpa only [ite_eq_right earlier] using agree
  have joined : pre ++ localWire = t := List.take_append_drop ..
  rw [← joined]
  change (R.protocol S.copies.protocol).reply n x (pre++localWire) m =
    (R.protocol S.copies.protocol).reply n y (pre++localWire) m
  simp only [PublicStop.Rule.protocol,S.copies.reply_at_copy n normal _ i pre localWire plen before m]
  congr 1
  change (S.setup n).replyWire _ _ localWire m = (S.setup n).replyWire _ _ localWire m
  simp only [CopySetup.replyWire,localEarly,ite_true]
  exact applied

/-- Every native reply strictly before the source cut is fixed by previous
copies and the selected leaf rows, for all possible sender messages. -/
theorem reply_before_source (leaf : LeafPast K f n normal i) (parent other : Parents K f n normal i)
    (t : Transcript) (early : t.length < sourceCut K f n normal i) (m : Message) :
    wire (A K f) n R (tape K f n normal i leaf parent) t m =
      wire (A K f) n R (tape K f n normal i leaf other) t m := by
  by_cases start : i.val * (A K f).copies.span n ≤ t.length
  · apply reply_selected K f n normal i R _ _ t m start
      (early.trans_le (V19SourceClock.boundary_le_preKey K f n normal i))
    simpa only [ite_eq_left early] using leaf_coins K f n normal i leaf parent other
  · let S := A K f
    let span := S.copies.span n
    have beforeCopy : t.length / span < i.val := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).2 (Nat.lt_of_not_ge start)
    let j : Fin (S.copies.count n) := ⟨t.length/span,beforeCopy.trans i.isLt⟩
    have equal : S.copies.receiverTape n (tape K f n normal i leaf parent) j =
        S.copies.receiverTape n (tape K f n normal i leaf other) j := by
      unfold tape
      rw [join_early S n i _ _ _ _ ⟨j,beforeCopy⟩,join_early S n i _ _ _ _ ⟨j,beforeCopy⟩]
      rfl
    have rep : S.copies.replyCopy n (tape K f n normal i leaf parent) t m =
        S.copies.replyCopy n (tape K f n normal i leaf other) t m := by
      unfold SharedCommitment.Copies.replyCopy
      have bound : t.length / S.copies.span n < S.copies.count n := j.isLt
      simp only [dite_eq_left bound]
      change (S.copies.selectedCode n j).reply (S.copies.receiverTape n (tape K f n normal i leaf parent) j)
        (S.copies.readCopy n t j) m =
        (S.copies.selectedCode n j).reply (S.copies.receiverTape n (tape K f n normal i leaf other) j)
          (S.copies.readCopy n t j) m
      rw [equal]
    change (R.protocol S.copies.protocol).reply n _ t m = (R.protocol S.copies.protocol).reply n _ t m
    simp only [PublicStop.Rule.protocol,SharedCommitment.Copies.protocol,rep]

/-- Between the two cuts only parent rows are read; earlier copies and the
already spent leaf rows can be changed while holding the state fixed. -/
theorem reply_between (leaf other : LeafPast K f n normal i) (parent : Parents K f n normal i)
    (t : Transcript) (late : sourceCut K f n normal i ≤ t.length) (early : t.length < maskCut K f n i)
    (m : Message) :
    wire (A K f) n R (tape K f n normal i leaf parent) t m =
      wire (A K f) n R (tape K f n normal i other parent) t m := by
  apply reply_selected K f n normal i R _ _ t m
    ((V19SourceClock.start_le_boundary K f n normal i).trans late) early
  simpa only [ite_eq_right (Nat.not_lt_of_ge late)] using parent_coins K f n normal i leaf other parent

end Grid

section Replay

open NativeSenderOpening ProverInstruments PrefixExecution
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ) (normal : (A K f).normal n = true)
  (i : Fin ((A K f).copies.count n))

private abbrev src := sourceCut K f n normal i
private abbrev stop := maskCut K f n i
private abbrev span := stop K f n i - src K f n normal i
private abbrev tap := tape K f n normal i
private abbrev cont := V19OrderedSuffix.interval (A K f) n D R

private theorem advance_clock (r : Tape (A K f) n) (j : ℕ) {p : Option (Row D)} {q : Row D}
    (seen : some q ∈ (V19OrderedSuffix.ordinary (A K f) n D R r j p).support) :
    ∃ x, p = some x ∧ q.transcript.length = x.transcript.length + 1 := by
  cases p with
  | none => simp [V19OrderedSuffix.ordinary] at seen
  | some p =>
    obtain ⟨z,_,observed⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases z with _ | ⟨m,c,s⟩
    · cases observed
    · simp only [answer] at observed
      split at observed
      · obtain rfl := Option.some.inj observed
        exact ⟨p,rfl,by simp⟩
      · contradiction

private theorem interval_clock (r : Tape (A K f) n) (j k : ℕ) (p : Option (Row D))
    (clock : ∀ x, p = some x → x.transcript.length = j) {q : Row D}
    (seen : some q ∈ (cont K f D R n r j p k).support) :
    q.transcript.length = j+k := by
  induction k generalizing q with
  | zero =>
    have eq : some q = p := by simpa [V19OrderedSuffix.interval] using seen
    simpa using clock q eq.symm
  | succ k ih =>
    obtain ⟨middle,got,passed⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨x,rfl,len⟩ := advance_clock K f D R n r (j+k) passed
    rw [len,ih got]
    rfl

private theorem ordinary_between (leaf other : LeafPast K f n normal i) (parents : Parents K f n normal i)
    (j : ℕ) (p : Option (Row D)) (clock : ∀ x, p = some x → x.transcript.length = j)
    (late : src K f n normal i ≤ j) (early : j < stop K f n i) :
    V19OrderedSuffix.ordinary (A K f) n D R (tap K f n normal i leaf parents) j p =
      V19OrderedSuffix.ordinary (A K f) n D R (tap K f n normal i other parents) j p := by
  cases p with
  | none => rfl
  | some p =>
    simp only [V19OrderedSuffix.ordinary]
    apply congrArg (PMF.map · ((C.send j p.transcript p.control).run p.state))
    funext result
    rcases result with _ | ⟨m,c,s⟩
    · rfl
    · change answer D n R p.transcript ⟨m,c,s,p.memory⟩ (wire (A K f) n R (tape K f n normal i leaf parents) p.transcript m) =
        answer D n R p.transcript ⟨m,c,s,p.memory⟩ (wire (A K f) n R (tape K f n normal i other parents) p.transcript m)
      rw [reply_between K f n normal i R leaf other parents p.transcript
        (by rwa [clock p rfl]) (by rwa [clock p rfl]) m]

theorem interval_between (leaf other : LeafPast K f n normal i) (parents : Parents K f n normal i)
    (j k : ℕ) (p : Option (Row D)) (clock : ∀ x, p = some x → x.transcript.length = j)
    (late : src K f n normal i ≤ j) (early : j+k ≤ stop K f n i) :
    cont K f D R n (tap K f n normal i leaf parents) j p k =
      cont K f D R n (tap K f n normal i other parents) j p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let x := tap K f n normal i leaf parents
    let y := tap K f n normal i other parents
    let μ := cont K f D R n x j p k
    change μ.bind (V19OrderedSuffix.ordinary (A K f) n D R x (j+k)) =
      (cont K f D R n y j p k).bind (V19OrderedSuffix.ordinary (A K f) n D R y (j+k))
    rw [← ih (by omega)]
    apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
    refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
    apply congrArg (PMF.bindOnSupport μ)
    funext row live
    apply ordinary_between K f D R n normal i leaf other parents (j+k) row ?_ (by omega) (by omega)
    intro post eq
    rw [eq] at live
    exact interval_clock K f D R n x j k p clock live

/-- Use the source instrument of the supplied physical recording, including
its guard and abort, and retain the original public data and sender control. -/
def captureSource : Option (Row D) → PMF (Option (Row D))
  | none => PMF.pure none
  | some p => ((D.capture (src K f n normal i) p.transcript p.control p.memory).run p.state).map
    (Option.map fun (_,mem,s) => {p with state := s, memory := mem})

variable (choose : Predicate D (A K f) n) (active : Active (A K f) n)

def sourceRows (r : Tape (A K f) n) : PMF (Option (Row D)) :=
  ((pruned D (A K f) n R choose r active).run (src K f n normal i)).bind (captureSource K f D n normal i)

theorem sourceRows_eq (leaf : LeafPast K f n normal i) (parents other : Parents K f n normal i) :
    sourceRows K f D R n normal i choose active (tap K f n normal i leaf parents) =
      sourceRows K f D R n normal i choose active (tap K f n normal i leaf other) := by
  unfold sourceRows
  rw [V19PendingPrefix.run_congr_before D (A K f) n R choose active _ _ _
    (reply_before_source K f n normal i R leaf parents other)]

theorem sourceRows_clock (r : Tape (A K f) n) {q : Row D}
    (live : some q ∈ (sourceRows K f D R n normal i choose active r).support) :
    q.transcript.length = src K f n normal i := by
  obtain ⟨x,before,found⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  cases x with
  | none => simp [captureSource] at found
  | some p =>
    obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp found
    rcases out with _ | ⟨m,c,s⟩
    · cases read
    · obtain rfl := Option.some.inj read
      exact (V19PendingPrefix.supported D (A K f) n R choose active r _ before).1

/-- The source prefix and measurement use the measured leaf rows. A fresh
uniform parent tape may then be drawn as the sole tape input of the native
interval. The private source record and any abort are preserved throughout. -/
theorem replay {X : Type} (finish : Option (Row D) → PMF X) :
    ((PMF.uniformOfFintype (FirstPast K f n normal i)).bind fun coins =>
      let r := join (A K f) n i (firstWidth_le K f n normal i) true coins (blankFuture (A K f) n i (firstWidth K f n normal i))
      (sourceRows K f D R n normal i choose active r).bind fun row =>
        (cont K f D R n r (src K f n normal i) row (span K f n normal i)).bind finish) =
    ((PMF.uniformOfFintype (LeafPast K f n normal i)).bind fun leaf =>
      (sourceRows K f D R n normal i choose active (tap K f n normal i leaf (blankParents K f n normal i))).bind fun row =>
        (PMF.uniformOfFintype (Parents K f n normal i)).bind fun parents =>
          (cont K f D R n (tap K f n normal i (blankLeaves K f n normal i) parents) (src K f n normal i)
            row (span K f n normal i)).bind finish) := by
  rw [← PermutationDecoder.map_uniform (layout K f n normal i).symm,PMF.bind_map,NativeTape.Reader.uniform_pair,PMF.bind_bind]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (LeafPast K f n normal i)))
  funext leaf
  rw [PMF.bind_map]
  change (PMF.uniformOfFintype (Parents K f n normal i)).bind (fun parents =>
    let r := tap K f n normal i leaf parents
    (sourceRows K f D R n normal i choose active r).bind fun row =>
      (cont K f D R n r (src K f n normal i) row (span K f n normal i)).bind finish) = _
  simp only [sourceRows_eq K f D R n normal i choose active leaf _ (blankParents K f n normal i)]
  rw [PMF.bind_comm]
  let r₀ := tap K f n normal i leaf (blankParents K f n normal i)
  let μ := sourceRows K f D R n normal i choose active r₀
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext row live
  apply congrArg (PMF.bind (PMF.uniformOfFintype (Parents K f n normal i)))
  funext parents
  rw [interval_between K f D R n normal i leaf (blankLeaves K f n normal i) parents _ _ row]
  · intro q eq
    rw [eq] at live
    exact sourceRows_clock K f D R n normal i choose active r₀ live
  · exact le_rfl
  · have cut := V19SourceClock.boundary_le_preKey K f n normal i
    exact Nat.add_sub_of_le cut ▸ le_rfl

end Replay

section Effect

open NativeSenderOpening ProverInstruments CompilerTarget
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ) (normal : (A I.wire f).normal n = true)
  (i : Fin ((A I.wire f).copies.count n))

def parentTapeLaw : PMF (Tape (A I.wire f) n) :=
  (PMF.uniformOfFintype (Parents I.wire f n normal i)).map
    (tape I.wire f n normal i (blankLeaves I.wire f n normal i))

theorem parentEffect (negate : Bool) (component : Fin ((A I.wire f).componentsPred n+1)) (p : Row D) :
    CompilerTarget.probability ((PMF.uniformOfFintype (Parents I.wire f n normal i)).bind fun z =>
      (V19SourceGuessEffect.HRecorded I f n R normal i D
        (tape I.wire f n normal i (blankLeaves I.wire f n normal i) z) p).bind
          (V19SourceGuessEffect.scoreMask I f n R normal i negate component)) =
    OpeningHybrid.born (V19SourceGuessEffect.mixedEffect I f n R normal i negate component
      (parentTapeLaw I f n normal i) p.transcript p.control) p.state.density := by
  rw [← V19SourceGuessEffect.mixedEffect_atom]
  simp only [parentTapeLaw,PMF.bind_map,V19SourceGuessEffect.H_recorded]
  rfl

end Effect

section Guarded

open ClassicalInteraction NativeSenderOpening ProverInstruments PrefixExecution RecorderInstrument
open V19OrderedRecorder V19BranchExecution

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I.wire f).normal n = true)

private abbrev G := A I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev clk := SourceClock.native I.wire f n normal

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev SourceContext (T padded estimates seeds indices fingerprints sites : ℕ) :=
  V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

variable (ops : Fin ((G I f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((G I f).copies.count n) → SourceContext T padded estimates seeds indices fingerprints sites)
  (root : Fin ((G I f).copies.count n) → Transcript → Message → C.Control →
    SourceContext T padded estimates seeds indices fingerprints sites → Plan Ω E (Bits (F.width n)) C.memory)
  (c : Fin ((G I f).componentsPred n+1))

private abbrev activeCopy := componentActive (G I f) n c
private abbrev guarded : Recording C :=
  V19GuardedTransfer.recorder I f C n normal ops initial root (fun w => some w) (W := W) c
private abbrev guardChoice : Predicate (guarded I f C n normal ops initial root c (W := W)) (G I f) n :=
  fun copy t m mem => V19ScheduledRecorder.choose I f n copy t m mem.lists

local notation "D₀" => (guarded I f C n normal ops initial root c (W := W))
local notation "S₀" => (G I f)
local notation "R₀" => (rule I f)
local notation "active₀" => (activeCopy I f n c)
local notation "choose₀" => (guardChoice I f C n normal ops initial root c (W := W))

variable (i : Fin ((G I f).copies.count n))

private theorem interior_no_source {j : ℕ} (late : src I.wire f n normal i < j) (early : j < stop I.wire f n i) :
    sourceAt S₀ n (clk I f n normal) j = none := by
  cases found : sourceAt S₀ n (clk I f n normal) j with
  | none => rfl
  | some k =>
    have eq : sourceCut I.wire f n normal k = j := sourceAt_some S₀ n (clk I f n normal) found
    rcases lt_trichotomy k.val i.val with old | same | later
    · have order := V19SourceClock.boundary_lt_of_copy_lt I.wire f n normal old
      change sourceCut I.wire f n normal k < sourceCut I.wire f n normal i at order
      exact (Nat.not_lt_of_ge late.le (eq ▸ order)).elim
    · have ki : k = i := Fin.ext same
      subst k
      exact (Nat.ne_of_lt late eq).elim
    · have order := V19SourceClock.preKey_lt_boundary_of_copy_lt I.wire f n normal later
      change stop I.wire f n i < sourceCut I.wire f n normal k at order
      exact (Nat.not_lt_of_ge early.le (eq ▸ order)).elim

private theorem no_digest {j : ℕ} (late : src I.wire f n normal i ≤ j) (early : j ≤ stop I.wire f n i) :
    scheduled S₀ n j = none := by
  cases found : scheduled S₀ n j with
  | none => rfl
  | some k =>
    have eq := scheduled_some S₀ n found
    by_cases old : k.val < i.val
    · have order := V19SourceClock.digest_lt_boundary_of_copy_lt I.wire f n normal old
      rw [eq] at order
      exact (Nat.not_lt_of_ge late order).elim
    · have offset := Nat.mul_le_mul_right ((S₀).copies.span n) (Nat.le_of_not_gt old)
      change k.val*(S₀).copies.span n + (S₀).firstRounds n + 1 = j at eq
      change j ≤ i.val*(S₀).copies.span n + (S₀).firstRounds n at early
      omega

private theorem keep_ordinary (r : Tape S₀ n) (j : ℕ) (noHit : scheduled S₀ n j = none)
    (p : Row D₀) (o : Option (Emission D₀)) :
    keep D₀ (next D₀ S₀ n R₀ choose₀ r j p o active₀) =
      o.bind fun e => answer D₀ n R₀ p.transcript e (wire S₀ n R₀ r p.transcript e.digest) := by
  cases o with
  | none => rfl
  | some e =>
    simp only [next,gate,noHit,Option.bind_some]
    cases answer D₀ n R₀ p.transcript e (wire S₀ n R₀ r p.transcript e.digest) <;> rfl

private theorem advance_source (r : Tape S₀ n) (p : Option (Row D₀)) :
    (pruned D₀ S₀ n R₀ choose₀ r active₀).advance (src I.wire f n normal i) p =
      (captureSource I.wire f D₀ n normal i p).bind
        (V19OrderedSuffix.ordinary S₀ n D₀ R₀ r (src I.wire f n normal i)) := by
  let j := src I.wire f n normal i
  have strict := V19SourceClock.boundary_lt_preKey I.wire f n normal i
  have post := no_digest I f n normal i (j := j+1) (by exact Nat.le_succ _) strict
  have off := no_digest I f n normal i (j := j) le_rfl strict.le
  cases p with
  | none => simp only [Process.advance,captureSource,PMF.pure_bind,V19OrderedSuffix.ordinary]
  | some p =>
    change (emit D₀ j p).map _ = _
    rw [V19SourceAbort.emit_no_post (F := F) (W := W) S₀ n (clk I f n normal) active₀ ops initial root some j
      (by simp only [post,Option.any]) p,emitBefore]
    simp only [captureSource,PMF.map_bind,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext result
    rcases result with _ | ⟨m,mem,s⟩
    · change (PMF.pure (none : Option (Emission D₀))).map _ = PMF.pure none
      rw [PMF.pure_map]
      rfl
    · simp only [Option.map_some,V19OrderedSuffix.ordinary,PMF.map_comp]
      apply congrArg (PMF.map · ((C.send j p.transcript p.control).run s))
      funext out
      simp only [Function.comp_apply]
      rw [keep_ordinary I f C n normal ops initial root c r j off]
      cases out <;> rfl

private theorem advance_between (r : Tape S₀ n) (j : ℕ) (late : src I.wire f n normal i < j)
    (early : j < stop I.wire f n i) (p : Option (Row D₀)) :
    (pruned D₀ S₀ n R₀ choose₀ r active₀).advance j p = V19OrderedSuffix.ordinary S₀ n D₀ R₀ r j p := by
  have pre := interior_no_source I f n normal i late early
  have post := no_digest I f n normal i (j := j+1) (by omega) early
  have off := no_digest I f n normal i (j := j) late.le early.le
  cases p with
  | none => rfl
  | some p =>
    change (emit D₀ j p).map _ = _
    rw [V19SourceAbort.emit_no_post (F := F) (W := W) S₀ n (clk I f n normal) active₀ ops initial root some j
      (by simp only [post,Option.any]) p,emitBefore,
      V19SourceAbort.capture_idle (F := F) (W := W) S₀ n (clk I f n normal) active₀ ops initial root some j
        (by simp only [pre,Option.any]) p,PMF.pure_bind]
    simp only [PMF.map_comp,Function.comp_def,V19OrderedSuffix.ordinary]
    apply congrArg (PMF.map · ((C.send j p.transcript p.control).run p.state))
    funext out
    rw [keep_ordinary I f C n normal ops initial root c r j off]
    cases out <;> rfl

theorem guarded_to_mask (r : Tape S₀ n) :
    (pruned D₀ S₀ n R₀ choose₀ r active₀).run (stop I.wire f n i) =
      (sourceRows I.wire f D₀ R₀ n normal i choose₀ active₀ r).bind fun p =>
        cont I.wire f D₀ R₀ n r (src I.wire f n normal i) p (span I.wire f n normal i) := by
  let j := src I.wire f n normal i
  let proc := pruned D₀ S₀ n R₀ choose₀ r active₀
  let μ := sourceRows I.wire f D₀ R₀ n normal i choose₀ active₀ r
  have aux (k : ℕ) (ok : j + (k+1) ≤ stop I.wire f n i) :
      proc.run (j+(k+1)) = μ.bind fun p => cont I.wire f D₀ R₀ n r j p (k+1) := by
    induction k with
    | zero =>
      change (proc.run j).bind (proc.advance j) = _
      simp only [μ,sourceRows,PMF.bind_bind,V19OrderedSuffix.interval,Nat.add_zero,PMF.pure_bind]
      apply congrArg (PMF.bind _)
      funext p
      exact advance_source I f C n normal ops initial root c i r p
    | succ k ih =>
      change (proc.run (j+(k+1))).bind (proc.advance (j+(k+1))) = _
      rw [ih (by omega)]
      change (μ.bind fun p => cont I.wire f D₀ R₀ n r j p (k+1)).bind
        ((pruned D₀ S₀ n R₀ choose₀ r active₀).advance (j+(k+1))) = _
      rw [funext (advance_between I f C n normal ops initial root c i r (j+(k+1)) (by omega) (by omega))]
      simp only [V19OrderedSuffix.interval,PMF.bind_bind]
  have strict : src I.wire f n normal i < stop I.wire f n i := V19SourceClock.boundary_lt_preKey I.wire f n normal i
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt strict))
  have anchor : j+(k+1) = stop I.wire f n i := by
    change span I.wire f n normal i = k+1 at h
    rw [← h]
    exact Nat.add_sub_of_le strict.le
  simpa only [h,anchor] using aux k anchor.le

/-- The guarded pre-root law consists of the measured source row followed
by an independent parent tape. The same root mask and source record are
returned, including failed source guards and public aborts. -/
theorem guarded_preRootLaw :
    V19RootCoverage.preRootLaw I f C n normal ops initial root c i (W := W) =
      (PMF.uniformOfFintype (LeafPast I.wire f n normal i)).bind fun leaf =>
        (sourceRows I.wire f D₀ R₀ n normal i choose₀ active₀
          (tap I.wire f n normal i leaf (blankParents I.wire f n normal i))).bind fun row =>
        (PMF.uniformOfFintype (Parents I.wire f n normal i)).bind fun parents =>
          (cont I.wire f D₀ R₀ n (tap I.wire f n normal i (blankLeaves I.wire f n normal i) parents)
            (src I.wire f n normal i) row (span I.wire f n normal i)).bind
            (V19RootCoverage.sendAtMask I f C n normal ops initial root c i (W := W)) := by
  unfold V19RootCoverage.preRootLaw
  change ((PMF.uniformOfFintype (FirstPast I.wire f n normal i)).bind fun coins =>
    let r := join S₀ n i (firstWidth_le I.wire f n normal i) true coins (blankFuture S₀ n i (firstWidth I.wire f n normal i))
    ((pruned D₀ S₀ n R₀ choose₀ r active₀).run (stop I.wire f n i)).bind
      (V19RootCoverage.sendAtMask I f C n normal ops initial root c i (W := W))) = _
  simp only [guarded_to_mask I f C n normal ops initial root c i,PMF.bind_bind]
  exact replay I.wire f D₀ R₀ n normal i choose₀ active₀
    (V19RootCoverage.sendAtMask I f C n normal ops initial root c i (W := W))

end Guarded

end
end OwfCommit.V19FreshParent
