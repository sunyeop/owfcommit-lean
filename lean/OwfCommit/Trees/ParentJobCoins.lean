import OwfCommit.Recording.Roots.FreshParent

/-! Public parent replies are the independently sampled triangular job rows
of the actual native tree reader. -/
namespace OwfCommit.ParentJobCoins

open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader ThresholdParameters
open TwoPhaseCommitment KeyInjection UnreadCoins
open scoped Classical

noncomputable section

abbrev width (js : Jobs) := (table js).width

private theorem width_append (a b : Jobs) : width (a++b) = width a + width b :=
  FreshParent.table_width_append a b

theorem row_length {m k : ℕ} (u : Rows m k) (j : ℕ) : (rowReplies j u).length = 2*m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rcases u with ⟨head,tail⟩
    simp only [rowReplies,List.length_cons,ih]
    omega

theorem replies_length (r : RowTape) (jobs : Jobs) : (repliesTo r jobs).length = clock jobs := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih =>
    rcases j with ⟨id,N⟩
    simp only [repliesTo,List.flatMap_cons,List.length_append,clock,List.map_cons,List.sum_cons,NodeSpec.rounds,row_length]
    exact congrArg (fun k => 2*N.challenges + k) ih

private theorem replies_congr (jobs : Jobs) (x y : RowTape)
    (same : ∀ j : ℕ × NodeSpec, j ∈ jobs → x j.1 j.2 = y j.1 j.2) : repliesTo x jobs = repliesTo y jobs := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    unfold repliesTo
    simp only [List.flatMap_cons]
    change rowReplies 0 (x j.1 j.2) ++ repliesTo x js = rowReplies 0 (y j.1 j.2) ++ repliesTo y js
    rw [same j List.mem_cons_self,ih (fun k mem => same k (List.mem_cons_of_mem _ mem))]

private theorem formed_ids (log : WidthLog) (jobs : List Job) (legal : wellFormed log jobs) :
    (jobs.map Job.id).Nodup ∧ ∀ k ∈ jobs.map Job.id, k ∉ log.map Prod.fst := by
  induction jobs generalizing log with
  | nil => simp
  | cons j jobs ih =>
    have next := ih (log++[j.publicWidth]) legal.2.2
    have fresh : j.id ∉ log.map Prod.fst := by
      intro seen
      obtain ⟨record,inLog,same⟩ := List.mem_map.mp seen
      have no := List.find?_eq_none.mp (Option.isNone_iff_eq_none.mp legal.2.1) record inLog
      simp [same] at no
    constructor
    · rw [List.map_cons,List.nodup_cons]
      exact ⟨fun here => next.2 _ here (by simp [Job.publicWidth]),next.1⟩
    · intro k seen
      rcases List.mem_cons.mp seen with eq | tail
      · exact eq ▸ fresh
      · exact fun mem => next.2 _ tail (List.mem_map.mpr (by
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

private theorem first_ids {n d pred : ℕ} (θ : Grid n (pred+1)) (normal : output n 0 < n) :
    let s := tree d θ normal (Nat.zero_lt_succ _)
    (((firstSources s).map Prod.fst) ++ ((firstParents s).map Prod.fst)).Nodup := by
  let s := tree d θ normal (Nat.zero_lt_succ _)
  let T := shapeTree false (inputWidth n d) s
  have good : wellFormed [] T.firstOrder := (grid_wellFormed θ normal (Nat.zero_lt_succ _)).1
  have ids := (formed_ids [] T.firstOrder good).1
  have eq (x : List Job) : (publicJobs x).map Prod.fst = x.map Job.id := by
    simp [publicJobs,List.map_map,Function.comp_def]
  change ((T.sources++T.parents).map Job.id).Nodup at ids
  rwa [List.map_append,← eq,← eq,(shape_jobs s _).1,(shape_jobs s _).2] at ids

def wordLaw : Jobs → PMF (List Message)
  | [] => PMF.pure []
  | (_,N)::jobs => (NativeIHSource.uniformRows N.outputWidth N.challenges).bind fun rows =>
      (wordLaw jobs).map (fun suffix => rowReplies 0 rows ++ suffix)

theorem wordLaw_append (a b : Jobs) : wordLaw (a++b) =
    (wordLaw a).bind fun first => (wordLaw b).map (first ++ ·) := by
  induction a with
  | nil => simp [wordLaw]; exact (PMF.map_id _).symm
  | cons j a ih =>
    rcases j with ⟨id,N⟩
    simp only [List.cons_append,wordLaw,ih,PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,
      Function.comp_def,List.append_assoc]

theorem wordLaw_length (jobs : Jobs) {words : List Message} (seen : words ∈ (wordLaw jobs).support) :
    words.length = clock jobs := by
  induction jobs generalizing words with
  | nil => simp [wordLaw] at seen; subst words; rfl
  | cons j jobs ih =>
    rcases j with ⟨id,N⟩
    obtain ⟨rows,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨suffix,live,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
    simp only [List.length_append,row_length,clock,List.map_cons,List.sum_cons,NodeSpec.rounds]
    exact congrArg (fun k => 2*N.challenges+k) (ih live)

/-- Every fixed prefix of whole jobs uses just their own sampled rows. -/
theorem wordLaw_take (a b : Jobs) : (wordLaw (a++b)).map (List.take (clock a)) = wordLaw a := by
  rw [wordLaw_append,PMF.map_bind]
  refine Eq.trans ?_ (PMF.bind_pure (wordLaw a))
  let μ := wordLaw a
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext first live
  rw [PMF.map_comp]
  have same : (List.take (clock a) ∘ fun suffix => first++suffix) = Function.const _ first := by
    funext suffix
    change (first++suffix).take (clock a) = first
    rw [← wordLaw_length a live]
    simp
  rw [same,PMF.map_const]

/-- Exact word law of the native table, drawing each job independently. -/
theorem table_wordLaw (jobs : Jobs) (nodup : (jobs.map Prod.fst).Nodup) :
    (table jobs).law.map (fun r => repliesTo r jobs) = wordLaw jobs := by
  induction jobs with
  | nil => simp [table,wordLaw,repliesTo,PMF.pure_map]
  | cons head rest ih =>
    rcases head with ⟨id,N⟩
    rw [List.map_cons,List.nodup_cons] at nodup
    simp only [table_law,tableLaw,wordLaw,PMF.map_bind,PMF.map_comp]
    apply congrArg (PMF.bind (NativeIHSource.uniformRows N.outputWidth N.challenges))
    funext rows
    rw [← ih nodup.2,table_law,PMF.map_comp]
    apply congrArg (fun encode => (tableLaw rest).map encode)
    funext tail
    simp only [Function.comp_apply]
    have same : repliesTo (insertRows id N rows tail) rest = repliesTo tail rest := by
      apply replies_congr
      intro j inRest
      have different : j.1 ≠ id := fun eq => nodup.1 (eq ▸ List.mem_map.mpr ⟨j,inRest,rfl⟩)
      simp [insertRows,different]
    change rowReplies 0 (insertRows id N rows tail id N) ++ repliesTo (insertRows id N rows tail) rest = _
    rw [insertedRows,same]

def tailBits (pre post : Jobs) (r : Bits (width (pre++post))) : Bits (width post) :=
  fun j => r ⟨width pre+j.val,by rw [width_append]; have := j.isLt; omega⟩

private theorem table_tail (pre post : Jobs) (r : Bits (width (pre++post))) (id : ℕ) (N : NodeSpec)
    (fresh : id ∉ pre.map Prod.fst) :
    (table (pre++post)).read r id N = (table post).read (tailBits pre post r) id N := by
  induction pre with
  | nil =>
    have eq : tailBits [] post r = r := by funext j; apply congrArg r; apply Fin.ext; change 0+j.val = j.val; omega
    rw [eq]
    rfl
  | cons job pre ih =>
    rcases job with ⟨h,M⟩
    let w := (rowTape M.challenges M.outputWidth).width
    let split := splitTape w (width (pre++post)) r
    have off : id ≠ h := fun eq => fresh (List.mem_cons.mpr (.inl eq))
    have old : id ∉ pre.map Prod.fst := fun mem => fresh (List.mem_cons_of_mem _ mem)
    change insertRows h M ((rowTape M.challenges M.outputWidth).read split.1)
      ((table (pre++post)).read split.2) id N = _
    simp only [insertRows,off,false_and,dite_false]
    rw [ih split.2 old]
    apply congrArg (fun q => (table post).read q id N)
    funext j
    apply congrArg r
    apply Fin.ext
    change w + (width pre + j.val) = (w + width pre) + j.val
    omega

private def readParent (shape : Shape) {r : ℕ} (tape : Bits r) : Bits (width (firstParents shape)) :=
  fun j => if fit : width (firstSources shape)+j.val < r then
    tape ⟨width (firstSources shape)+j.val,fit⟩ else false

private def SuffixPublic {H input a b u v : _} (shape : Shape) (T : TreeCode H input a b u v) : Prop :=
  ∀ (tape : Bits v) (t : Transcript) (m : Message), clock (firstSources shape) ≤ t.length →
    let words := repliesTo ((table (firstParents shape)).read (readParent shape tape)) (firstParents shape)
    T.firstReply tape t m = words[t.length-clock (firstSources shape)]?.getD []

private theorem changeClocks {H input a b a' b' u v : _} (shape : Shape) (ha : a = a') (hb : b = b')
    (T : TreeCode H input a b u v) (ok : SuffixPublic shape T) :
    SuffixPublic shape (ha ▸ hb ▸ T : TreeCode H input a' b' u v) := by
  cases ha
  cases hb
  exact ok

private theorem normal_suffix {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    SuffixPublic (tree d θ h (Nat.zero_lt_succ _)) (ProtocolGrid.normalCode f h target mask θ) := by
  unfold ProtocolGrid.normalCode
  apply changeClocks
  intro r t m after
  let s := tree d θ h (Nat.zero_lt_succ _)
  let a := firstSources s
  let b := firstParents s
  let fits := (ProtocolGrid.clock_width_agreement (d := d) θ (ProtocolGrid.firstVariant h) h (Nat.zero_lt_succ _)).2.2.le
  let u := (splitTape (width (a++b)) (width (secondOrder s)) (ProtocolGrid.prefixBits fits r)).1
  let row := (table (a++b)).read u
  have low : width (a++b) ≤ (receiver s).width := Nat.le_add_right _ _
  have sub : tailBits a b u = readParent s r := by
    funext j
    have internal : width a + j.val < width (a++b) := by
      rw [width_append]
      have := j.isLt
      omega
    have outer : width a + j.val < (receiver (ProtocolGrid.normalShape d pred h)).width := internal.trans_le (low.trans fits)
    change r (Fin.castLE fits (Fin.castAdd (width (secondOrder s)) ⟨width a+j.val,internal⟩)) =
      (if yes : width a+j.val < _ then r ⟨width a+j.val,yes⟩ else false)
    rw [dite_eq_left outer]
    exact congrArg r (Fin.ext rfl)
  have append : repliesTo row (a++b) = repliesTo row a ++ repliesTo row b := by simp only [repliesTo,List.flatMap_append]
  have IDs := List.nodup_append.mp (first_ids (d := d) θ h)
  have parent : repliesTo row b = repliesTo ((table b).read (tailBits a b u)) b := by
    apply replies_congr
    intro j member
    apply table_tail
    intro inFirst
    exact IDs.2.2 _ inFirst _ (List.mem_map.mpr ⟨j,member,rfl⟩) rfl
  change (repliesTo row (a++b))[t.length]?.getD [] =
    (repliesTo ((table b).read (readParent s r)) b)[t.length-clock a]?.getD []
  rw [append,List.getElem?_append_right (by rw [replies_length]; exact after),replies_length,parent,sub]

section Selected

open PrivateStopping
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)

private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n))

private abbrev S := SourceCompletion.shape K f n normal i
abbrev jobs := firstParents (S K f n normal i)
private abbrev first := UnreadCoins.firstWidth K f n normal i
private abbrev leafWidth := FreshParent.sourceWidth K f n normal i
private abbrev fullFit := UnreadCoins.firstWidth_le K f n normal i
private abbrev leafFit := FreshParent.sourceWidth_le K f n normal i
private abbrev src := FreshParent.sourceCut K f n normal i
private abbrev cut := FreshParent.maskCut K f n i

theorem jobs_nodup : ((jobs K f n normal i).map Prod.fst).Nodup := by
  let h := (ProtocolGrid.normal_iff K f n).mp normal
  let θ := ProtocolGrid.thresholdAt K f n h ((A K f).copies.pair n i).1
  exact (List.nodup_append.mp (first_ids (d := d n) θ h)).2.1

def align : FreshParent.Parents K f n normal i ≃ Bits (width (jobs K f n normal i)) :=
  Equiv.arrowCongr (finCongr (FreshParent.parents_size K f n normal i)) (Equiv.refl Bool)

def words (tape : FreshParent.Parents K f n normal i) : List Message :=
  repliesTo ((table (jobs K f n normal i)).read (align K f n normal i tape)) (jobs K f n normal i)

theorem words_length (tape : FreshParent.Parents K f n normal i) :
    (words K f n normal i tape).length = SourceCompletion.parentRounds K f n normal i :=
  replies_length _ _

theorem words_law :
    (PMF.uniformOfFintype (FreshParent.Parents K f n normal i)).map (words K f n normal i) =
      wordLaw (jobs K f n normal i) := by
  change (PMF.uniformOfFintype _).map ((fun u : Bits (width (jobs K f n normal i)) =>
    repliesTo ((table (jobs K f n normal i)).read u) (jobs K f n normal i)) ∘ align K f n normal i) = _
  rw [← PMF.map_comp,PermutationDecoder.map_uniform (align K f n normal i)]
  have law := table_wordLaw _ (jobs_nodup K f n normal i)
  rwa [NativeTape.Reader.law,PMF.map_comp] at law

private theorem selected_suffix : SuffixPublic (S K f n normal i)
    ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2) := by
  let h := (ProtocolGrid.normal_iff K f n).mp normal
  exact ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun θ {_ _ _ _ _ _} T => SuffixPublic (tree (d n) θ h (Nat.zero_lt_succ _)) T)
    (normal_suffix (f n) h (K.target n) ToeplitzMask.bitHash)

private theorem read_selected (leaf : FreshParent.LeafPast K f n normal i)
    (parent : FreshParent.Parents K f n normal i) :
    let wireTape := FreshParent.tape K f n normal i leaf parent
    let localTape := ((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n wireTape i)
    readParent (S K f n normal i) localTape = align K f n normal i parent := by
  let wireTape := FreshParent.tape K f n normal i leaf parent
  let u := ((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n wireTape i)
  let v := (splitTree (leafFit K f n normal i)).symm (leaf.1,parent)
  have left : (splitTree (fullFit K f n normal i) u).1 = v :=
    congrArg Prod.fst (join_selected (A K f) n i (fullFit K f n normal i) true
      ((FreshParent.layout K f n normal i).symm (leaf,parent)) _).2.2
  funext j
  have combined : first K f n normal i = leafWidth K f n normal i + width (jobs K f n normal i) :=
    FreshParent.firstWidth_eq K f n normal i
  have localFit : leafWidth K f n normal i + j.val < first K f n normal i := by
    rw [combined]
    exact Nat.add_lt_add_left j.isLt _
  let k : Fin (first K f n normal i) := ⟨leafWidth K f n normal i+j.val,localFit⟩
  have outside : leafWidth K f n normal i + j.val < (A K f).treeReceiver n := localFit.trans_le (fullFit K f n normal i)
  have eq₁ : u ⟨leafWidth K f n normal i+j.val,outside⟩ = v k := by
    have eq : Fin.castLE (fullFit K f n normal i) k = ⟨leafWidth K f n normal i+j.val,outside⟩ := Fin.ext rfl
    simpa only [splitTree_first,eq] using congrFun left k
  let j' : Fin (first K f n normal i - leafWidth K f n normal i) :=
    Fin.cast (FreshParent.parents_size K f n normal i).symm j
  have eq₂ : (splitTree (leafFit K f n normal i) v).2 j' = parent j' :=
    congrFun (congrArg Prod.snd ((splitTree (leafFit K f n normal i)).apply_symm_apply (leaf.1,parent))) j'
  change v k = parent j' at eq₂
  change (if yes : leafWidth K f n normal i + j.val < _ then u ⟨_,yes⟩ else false) = parent j'
  rw [dite_eq_left outside,eq₁,eq₂]

/-- The selected native copy reads these messages at the post-source
clocks. A public abort still suppresses its reply in the original way. -/
theorem reply_word (R : PublicStop.Rule) (leaf : FreshParent.LeafPast K f n normal i)
    (parent : FreshParent.Parents K f n normal i) (t : Transcript) (m : Message)
    (late : src K f n normal i ≤ t.length) (early : t.length < cut K f n i) :
    wire (A K f) n R (FreshParent.tape K f n normal i leaf parent) t m =
      if R.valid n t && R.senderOK n t m then
        (words K f n normal i parent)[t.length-src K f n normal i]?.getD [] else [] := by
  let A₀ := A K f
  let before := i.val * A₀.copies.span n
  let left := t.take before
  let loc := t.drop before
  let wireTape := FreshParent.tape K f n normal i leaf parent
  have start : before ≤ t.length := (SourceCompletion.start_le_boundary K f n normal i).trans late
  have leftLen : left.length = before := by rw [List.length_take,Nat.min_eq_left start]
  have locLen : loc.length = t.length-before := List.length_drop ..
  have inFirst : loc.length < A₀.firstRounds n := by
    change t.length < before+A₀.firstRounds n at early
    rw [locLen]
    omega
  have room : loc.length < A₀.copies.span n := by
    change loc.length < A₀.firstRounds n+3+A₀.secondRounds n+1
    omega
  have done : clock (firstSources (S K f n normal i)) ≤ loc.length := by
    rw [locLen]
    change before+clock (firstSources (S K f n normal i)) ≤ t.length at late
    omega
  have eq : loc.length-clock (firstSources (S K f n normal i)) = t.length-src K f n normal i := by
    rw [locLen, Nat.sub_sub]
    rfl
  let treeTape := (A₀.setup n).receiverTreeTape (A₀.copies.receiverTape n wireTape i)
  have native := selected_suffix K f n normal i treeTape loc m done
  dsimp only at native
  have alignEq : readParent (S K f n normal i) treeTape = align K f n normal i parent :=
    read_selected K f n normal i leaf parent
  rw [alignEq,eq] at native
  have split : left ++ loc = t := List.take_append_drop ..
  rw [← split]
  change (R.protocol A₀.copies.protocol).reply n wireTape (left++loc) m = _
  simp only [PublicStop.Rule.protocol,A₀.copies.reply_at_copy n normal _ i left loc leftLen room m]
  congr 1
  change (A₀.setup n).replyWire (A₀.tree n _ _) _ loc m = _
  simp only [CopySetup.replyWire,inFirst,ite_true]
  simpa only [split,words] using native

end Selected

end
end OwfCommit.ParentJobCoins
