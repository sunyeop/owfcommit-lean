import OwfCommit.Trees.ProtocolGrid
import OwfCommit.Commitment.PublicStop

/-!
# Public messages and aborts in a scheduled tree execution

Each exchange is checked against the rule for its slot. Prefix closure ensures that a
malformed exchange cannot be repaired by extending the history.
-/

namespace OwfCommit.ExchangeGrammar

open NativeHonestTree NativeTape.Reader InteractiveHashing HonestOpening TwoPhaseCommitment

noncomputable section

structure ExchangeRule where
  senderOK : Message → Bool
  replyOK : Message → Bool

def ExchangeRule.accepts (R : ExchangeRule) (p : Message × Message) : Bool :=
  R.senderOK p.1 && R.replyOK p.2

abbrev ExchangeRules := List ExchangeRule

/-- Every triangular pivot receives a row only after its public blank
prompt, then requires a one-bit response and a blank acknowledgment. -/
def rowRules : (m k position : ℕ) → ExchangeRules
  | 0, _, _ => []
  | m+1, k, position =>
    ⟨List.isEmpty, fun row => (decodeRow (k+m) position row).isSome⟩ ::
      ⟨fun word => word.length == 1, List.isEmpty⟩ :: rowRules m k (position+1)

def valid : ExchangeRules → Transcript → Bool
  | _, [] => true
  | [], _ :: _ => false
  | rule :: rules, exchange :: tail => rule.accepts exchange && valid rules tail

@[simp] theorem valid_empty (rules : ExchangeRules) : valid rules [] = true := by
  cases rules <;> rfl

theorem valid_prefix (rules : ExchangeRules) (p tail : Transcript)
    (whole : valid rules (p++tail) = true) : valid rules p = true := by
  induction p generalizing rules with
  | nil => exact valid_empty _
  | cons a p ih =>
    cases rules with
    | nil => cases whole
    | cons rule rules =>
      obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp whole
      exact Bool.and_eq_true_iff.mpr ⟨ha,ih rules hp⟩

theorem valid_append (left right : ExchangeRules) (a b : Transcript) (size : a.length = left.length) :
    valid (left++right) (a++b) = (valid left a && valid right b) := by
  induction left generalizing a with
  | nil =>
    cases a with
    | nil => rfl
    | cons _ _ => cases size
  | cons rule left ih =>
    cases a with
    | nil => cases size
    | cons a tail =>
      have hs : tail.length = left.length := Nat.succ.inj size
      simp only [List.cons_append, valid, ih tail hs, Bool.and_assoc]

theorem rowRules_length (m k position : ℕ) : (rowRules m k position).length = 2*m := by
  induction m generalizing position with
  | zero => rfl
  | succ m ih =>
    change (rowRules m k (position+1)).length + 1 + 1 = 2*(m+1)
    rw [ih]
    omega

def phaseRules (jobs : Jobs) : ExchangeRules :=
  jobs.flatMap fun (_,N) => rowRules N.challenges N.outputWidth 0

theorem phaseRules_length (jobs : Jobs) : (phaseRules jobs).length = NativeTreeProtocol.clock jobs := by
  simp [phaseRules, List.length_flatMap, NativeTreeProtocol.clock, rowRules_length, NodeSpec.rounds]

def phaseValid (jobs : Jobs) (t : Transcript) : Bool := valid (phaseRules jobs) t

theorem phaseValid_prefix (jobs : Jobs) (t u : Transcript) (whole : phaseValid jobs (t++u) = true) :
    phaseValid jobs t = true := valid_prefix _ _ _ whole

/-- The first malformed receiver row is rejected even though both message
fields are blank. The pivot requires a nonempty row. -/
theorem invalid_empty_row (N : NodeSpec) (head : ℕ) (jobs : Jobs) (tail : Transcript) :
    phaseValid ((head,N)::jobs) (([],[]) :: tail) = false := by
  have positive : 0 < N.challenges := Nat.sub_pos_of_lt N.outputFit
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  simp [phaseValid, phaseRules, hm, rowRules, valid, ExchangeRule.accepts, decodeRow]

private theorem valid_expand_decode {m k : ℕ} (position : ℕ) (t : Transcript)
    {decoded : PublicTranscript m k} (h : decodeFrom m k position t = some decoded) :
    valid (rowRules m k position) (expand t) = true ∧ (expand t).length = 2*m := by
  induction m generalizing position t with
  | zero =>
    cases t with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ _ => cases h
  | succ m ih =>
    cases t with
    | nil => cases h
    | cons exchange tail =>
      obtain ⟨answer,row⟩ := exchange
      cases answer with
      | nil => cases h
      | cons b rest =>
        cases rest with
        | cons c rest => cases h
        | nil =>
          cases hr : decodeRow (k+m) position row with
          | none => simp [decodeFrom, hr] at h
          | some suffix =>
            cases ht : decodeFrom m k (position+1) tail with
            | none => simp [decodeFrom, hr, ht] at h
            | some inner =>
              have hd := ih (position+1) tail ht
              constructor
              · simp [expand, rowRules, valid, ExchangeRule.accepts, hr]
                exact hd.1
              · change (expand tail).length + 1 + 1 = 2*(m+1)
                rw [hd.2]
                omega

private def Complete (jobs : Jobs) (t : Transcript) : Prop :=
  t.length = (phaseRules jobs).length ∧ phaseValid jobs t = true

private theorem Complete.nil : Complete [] [] := ⟨rfl,rfl⟩

private theorem Complete.append {jobs other : Jobs} {t u : Transcript}
    (ht : Complete jobs t) (hu : Complete other u) : Complete (jobs++other) (t++u) := by
  have rule : phaseRules (jobs++other) = phaseRules jobs ++ phaseRules other := List.flatMap_append
  refine ⟨by rw [rule, List.length_append, List.length_append, ht.1, hu.1], ?_⟩
  unfold phaseValid
  rw [rule, valid_append _ _ _ _ ht.1]
  exact Bool.and_eq_true_iff.mpr ⟨ht.2,hu.2⟩

private theorem Complete.flatten {arity : ℕ} (jobs : Fin arity → Jobs) (wires : Fin arity → Transcript)
    (good : ∀ i, Complete (jobs i) (wires i)) :
    Complete (List.ofFn jobs).flatten (List.ofFn wires).flatten := by
  induction arity with
  | zero => exact Complete.nil
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    exact (good 0).append (ih (fun i => jobs i.succ) (fun i => wires i.succ) (fun i => good i.succ))

private theorem complete_record (id : ℕ) (N : NodeSpec) (r : NodeRecord) (checked : N.validRecord r = true) :
    Complete [(id,N)] (expand r.transcript) := by
  obtain ⟨_,_,_,t,ht⟩ := N.checked_record_fields r checked
  obtain ⟨good,len⟩ := valid_expand_decode 0 r.transcript ht
  exact ⟨len.trans (by simp [phaseRules,rowRules_length]), by simpa [phaseRules,phaseValid] using good⟩

private theorem expand_flatten {α : Type} {arity : ℕ} (f : α → Transcript) (items : Fin arity → List α) :
    (List.ofFn items).flatten.flatMap f = (List.ofFn fun i => (items i).flatMap f).flatten := by
  induction arity with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, List.flatMap_append, ih]

private theorem first_records (F : Shape) (t : FirstTree) (ok : F.validFirst t = true) :
    Complete (firstSources F) ((NativeHonestTree.FirstTree.sources t).flatMap fun r => expand r.transcript) ∧
      Complete (firstParents F) ((NativeHonestTree.FirstTree.parents t).flatMap fun r => expand r.transcript) := by
  induction F generalizing t with
  | source id p q =>
    cases t with
    | parent => cases ok
    | leaf r y =>
      have hr : p.validRecord r = true := (Bool.and_eq_true_iff.mp ok).1
      exact ⟨by simpa [firstSources,NativeHonestTree.FirstTree.sources] using complete_record id p r hr, Complete.nil⟩
  | parent id p q ar ch ih =>
    cases t with
    | leaf => cases ok
    | parent r ar' kids =>
      have equal : ar = ar' := by
        by_contra h
        simp [Shape.validFirst,h] at ok
      subst ar'
      simp [Shape.validFirst, List.all_eq_true] at ok
      have checkedChild (i : Fin ar) := ih i (kids i) (ok.2 i)
      constructor
      · rw [firstSources, NativeHonestTree.FirstTree.sources, expand_flatten]
        exact Complete.flatten _ _ (fun i => (checkedChild i).1)
      · rw [firstParents, NativeHonestTree.FirstTree.parents, List.flatMap_append, expand_flatten]
        exact (Complete.flatten _ _ (fun i => (checkedChild i).2)).append (by
          simpa using complete_record id p r ok.1.1)

theorem first_grammar (F : Shape) (t : FirstTree) (ok : F.validFirst t = true) :
    phaseValid (firstSources F ++ firstParents F)
        ((NativeHonestTree.FirstTree.records t).flatMap fun r => expand r.transcript) = true := by
  obtain ⟨src,par⟩ := first_records F t ok
  simpa [NativeHonestTree.FirstTree.records,List.flatMap_append] using (src.append par).2

theorem second_grammar (F : Shape) (t : HonestOpening.Tree) (ok : F.validSecond t = true) :
    phaseValid (secondOrder F) ((secondRecords t).flatMap fun r => expand r.transcript) = true := by
  suffices h : Complete (secondOrder F) ((secondRecords t).flatMap fun r => expand r.transcript) from h.2
  induction F generalizing t with
  | source id p q =>
    cases t with
    | parent => cases ok
    | leaf _ r _ x =>
      exact by simpa [secondOrder,secondRecords] using complete_record id q r (Bool.and_eq_true_iff.mp ok).1
  | parent id p q ar ch ih =>
    cases t with
    | leaf => cases ok
    | parent _ r ar' kids =>
      have equal : ar = ar' := by
        by_contra h
        simp [Shape.validSecond,h] at ok
      subst ar'
      simp [Shape.validSecond, List.all_eq_true] at ok
      rw [secondOrder, secondRecords, List.flatMap_append, expand_flatten]
      exact (Complete.flatten _ _ (fun i => ih i (kids i) (ok.2 i))).append (by
        simpa using complete_record id q r ok.1.1)

private def reject : ExchangeRule := ⟨fun _ => false,fun _ => false⟩

def atExchange (rules : ExchangeRules) (i : ℕ) : ExchangeRule := rules[i]?.getD reject

theorem valid_atExchange (rules : ExchangeRules) (t : Transcript) (h : valid rules t = true)
    (i : ℕ) (hi : i < t.length) : (atExchange rules i).accepts t[i] = true := by
  induction t generalizing rules i with
  | nil => simp at hi
  | cons here tail ih =>
    cases rules with
    | nil => cases h
    | cons rule later =>
      obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero => exact head
      | succ j => exact ih later rest j (Nat.lt_of_succ_lt_succ hi)

private def blank : ExchangeRule := ⟨List.isEmpty,List.isEmpty⟩

/-- Copy grammar tests the native phase words and the visible envelope in
their chronological slots. -/
structure CopyFormat where
  first : Jobs
  second : Jobs
  outputWidth : ℕ
  keyWidth : ℕ
  digestWidth : ℕ
  seedWidth : ℕ

namespace CopyFormat

def firstRounds (F : CopyFormat) : ℕ := NativeTreeProtocol.clock F.first
def secondRounds (F : CopyFormat) : ℕ := NativeTreeProtocol.clock F.second
def span (F : CopyFormat) : ℕ := F.firstRounds+3+F.secondRounds+1

def openerPrefix (F : CopyFormat) : ExchangeRules :=
  phaseRules F.first ++ [⟨fun w => w.length == F.outputWidth, fun w => w.length == F.keyWidth⟩,
    ⟨fun w => w.length == F.digestWidth, fun w => w.length == 1⟩]

def remaining (F : CopyFormat) (second : Bool) : ExchangeRules :=
  if second then
    ⟨fun w => decide (F.outputWidth ≤ w.length), fun w => w == [true]⟩ ::
      phaseRules F.second ++ [⟨fun w => w.length == F.outputWidth, List.isEmpty⟩]
  else
    ⟨fun w => w.length == F.seedWidth+1, fun w => w == [true]⟩ ::
      List.replicate (F.secondRounds+1) blank

def rules (F : CopyFormat) (second : Bool) : ExchangeRules := F.openerPrefix ++ F.remaining second

def choseSecond (F : CopyFormat) (t : Transcript) : Bool :=
  ((t[F.firstRounds+1]?).map Prod.snd) == some [true]

def next (F : CopyFormat) (t : Transcript) : ExchangeRule := atExchange (F.rules (F.choseSecond t)) t.length

theorem openerPrefix_length (F : CopyFormat) : F.openerPrefix.length = F.firstRounds + 2 := by
  simp [openerPrefix,phaseRules_length,firstRounds]

/-- Branch choice is read exclusively from the already transmitted branch
bit. Earlier rule slots are shared by both choices. -/
theorem next_eq_atExchange (F : CopyFormat) (t : Transcript) (i : ℕ)
    (hi : i < t.length) : F.next (t.take i) = atExchange (F.rules (F.choseSecond t)) i := by
  have len : (t.take i).length = i := by simp [List.length_take, Nat.min_eq_left hi.le]
  unfold next
  rw [len]
  by_cases hb : F.firstRounds+1 < i
  · have branch : F.choseSecond (t.take i) = F.choseSecond t := by
      unfold choseSecond
      have ht : F.firstRounds+1 < t.length := hb.trans hi
      have has : F.firstRounds+1 < (t.take i).length := by rwa [len]
      rw [List.getElem?_eq_getElem has, List.getElem?_eq_getElem ht, List.getElem_take]
    rw [branch]
  · have indexOK : i < F.openerPrefix.length := by rw [openerPrefix_length]; omega
    simp [atExchange,rules,List.getElem?_append_left indexOK]

theorem valid_slot (F : CopyFormat) (t : Transcript) (h : valid (F.rules (F.choseSecond t)) t = true)
    (i : ℕ) (hi : i < t.length) :
    (F.next (t.take i)).accepts t[i] = true := by
  rw [next_eq_atExchange F t i hi]
  exact valid_atExchange _ _ h i hi

end CopyFormat

private def completeRules (checks : ExchangeRules) (wire : Transcript) : Prop :=
  wire.length = checks.length ∧ valid checks wire = true

private theorem completeRules_append {A B : ExchangeRules} {x y : Transcript}
    (h : completeRules A x) (g : completeRules B y) : completeRules (A++B) (x++y) := by
  refine ⟨by rw [List.length_append, List.length_append, h.1,g.1], ?_⟩
  rw [valid_append _ _ _ _ h.1]
  exact Bool.and_eq_true_iff.mpr ⟨h.2,g.2⟩

private theorem blank_grammar (n : ℕ) :
    valid (List.replicate n blank) (List.replicate n ([],[])) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,valid,blank,ExchangeRule.accepts]
    exact ih

private theorem treeLength (send : Transcript → Message) (reply : Transcript → Message → Message) (n : ℕ) :
    ((TwoPhaseCommitment.step send reply)^[n] []).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', TwoPhaseCommitment.step, ih]

variable {H : Primitives} {input r₁ r₂ sender receiver : ℕ}

def copyFormat (F : Shape) (S : CopySetup H input) : CopyFormat where
  first := firstSources F ++ firstParents F
  second := secondOrder F
  outputWidth := input+1
  keyWidth := S.keyWidth
  digestWidth := S.outputWidth
  seedWidth := S.seedWidth

/-- A real tree whose opened wires have the expected native formats. -/
def NativeGrammar (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape) : Prop :=
  (ProtocolGrid.firstClock F = r₁ ∧ ProtocolGrid.secondClock F = r₂) ∧
  ∀ s r, let a := T.honest s r
    phaseValid (firstSources F ++ firstParents F) (T.firstWire (T.firstProof (T.firstFromTree a.tree))) = true ∧
      phaseValid (secondOrder F) (T.secondWire a.tree) = true

private theorem NativeGrammar.guarded (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape)
    (hf hs) (clocks : ProtocolGrid.firstClock F = r₁ ∧ ProtocolGrid.secondClock F = r₂)
    (first : ∀ f, T.firstWire f = (NativeHonestTree.FirstTree.records f).flatMap fun d => expand d.transcript)
    (second : ∀ t, T.secondWire t = (secondRecords t).flatMap fun d => expand d.transcript) :
    NativeGrammar (guardShape T F hf hs) F := by
  refine ⟨clocks, fun s r => ?_⟩
  have nativeFirst := first_grammar F _ (hf s r)
  have nativeSecond := second_grammar F _ (hs s r)
  simpa only [guardShape, T.firstProjection, guardedWire, hf s r, hs s r, ite_true, first, second] using
    And.intro nativeFirst nativeSecond

private theorem NativeGrammar.checkedCode {n width u v : ℕ} (code : Bits n → Message) (F : Shape)
    (image : Message → Message) (target : Message → Message → Message) (mask : Message → Message → Bool)
    (fw : ∀ x, (image (code x)).length = u) (sw : ∀ x, (code x).length = v)
    (order₁ : wellFormed [] (NativeTreeProtocol.shapeTree false u F).firstOrder)
    (order₂ : wellFormed [] (NativeTreeProtocol.shapeTree true v F).postorder)
    (roots : (NativeTreeProtocol.rootSpec F).1.outputWidth = width+1 ∧
      (NativeTreeProtocol.rootSpec F).2.outputWidth = width+1) :
    NativeGrammar (NativeTreeProtocol.checkedCode code F image target mask fw sw order₁ order₂ roots) F := by
  unfold NativeTreeProtocol.checkedCode Program.checkedTreeCode
  apply NativeGrammar.guarded
  · exact ⟨rfl,rfl⟩
  · intro f
    rfl
  · intro t
    rfl

private theorem NativeGrammar.changeRounds {q₁ q₂ : ℕ} (h₁ : r₁ = q₁) (h₂ : r₂ = q₂)
    (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape) (h : NativeGrammar T F) :
    NativeGrammar (h₁ ▸ h₂ ▸ T : TreeCode H input q₁ q₂ sender receiver) F := by
  cases h₁
  cases h₂
  exact h

theorem normalGrammar {n d pred : ℕ} (f : Bits n → Bits d) (h : ThresholdParameters.output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool)
    (θ : ThresholdParameters.Grid n (pred+1)) :
    NativeGrammar (ProtocolGrid.normalCode f h target mask θ)
      (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) := by
  have one : NativeGrammar (ThresholdParameters.code f θ h target mask)
      (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) := by
    unfold ThresholdParameters.code
    exact NativeGrammar.checkedCode ..
  unfold ProtocolGrid.normalCode
  apply NativeGrammar.changeRounds
  refine ⟨one.1, fun s r => ?_⟩
  exact one.2 _ _

/-- A complete honest native copy passes the public sequential grammar. -/
theorem honest_copy (T : TreeCode H input r₁ r₂ sender receiver) (F : Shape)
    (h : NativeGrammar T F) (S : CopySetup H input)
    (b : Bool) (s : Bits (S.senderCoins sender)) (r : Bits (S.receiverCoins receiver)) :
    let C := copyFormat F S
    let t := (S.copyCode T).transcript b s r
    valid (C.rules (C.choseSecond t)) t = true := by
  let C := copyFormat F S
  let a := T.honest (S.senderTreeTape s) (S.receiverTreeTape r)
  let f := T.firstFromTree a.tree
  let first := T.firstWire (T.firstProof f)
  let second := T.secondWire a.tree
  let t := (S.copyCode T).transcript b s r
  have parts := S.copy_transcript_parts T b s r
  have firstLen : first.length = r₁ := by
    change (T.firstWire _).length = r₁
    rw [(T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)).1, treeLength]
  have secondLen : second.length = r₂ := by
    change (T.secondWire _).length = r₂
    rw [(T.honestSecond (S.senderTreeTape s) (S.receiverTreeTape r)).1, treeLength]
  have r₁eq : C.firstRounds = r₁ := h.1.1
  have r₂eq : C.secondRounds = r₂ := h.1.2
  have firstOK : completeRules (phaseRules C.first) first := by
    refine ⟨firstLen.trans (r₁eq.symm.trans (phaseRules_length _).symm), ?_⟩
    exact (h.2 (S.senderTreeTape s) (S.receiverTreeTape r)).1
  have secondOK : completeRules (phaseRules C.second) second := by
    refine ⟨secondLen.trans (r₂eq.symm.trans (phaseRules_length _).symm), ?_⟩
    exact (h.2 (S.senderTreeTape s) (S.receiverTreeTape r)).2
  let header : Transcript :=
    [(List.ofFn (maskString a.first (S.sigma s)), List.ofFn (S.key r)),
      (H.targetHash (List.ofFn (S.key r)) (List.ofFn (S.sigma s)), [S.branch r])]
  have headOK : completeRules (C.openerPrefix.drop (phaseRules C.first).length) header := by
    have eq : C.openerPrefix.drop (phaseRules C.first).length =
        [⟨fun w => w.length == C.outputWidth, fun w => w.length == C.keyWidth⟩,
          ⟨fun w => w.length == C.digestWidth, fun w => w.length == 1⟩] := by
      simp [CopyFormat.openerPrefix]
    rw [eq]
    refine ⟨rfl,?_⟩
    simp [header,valid,ExchangeRule.accepts,C,copyFormat,S.hashWidth,-List.ofFn_succ]
  have prefixOK : completeRules C.openerPrefix (first++header) := by
    have eq : C.openerPrefix = phaseRules C.first ++ C.openerPrefix.drop (phaseRules C.first).length := by
      simp [CopyFormat.openerPrefix]
    nth_rewrite 1 [eq]
    exact completeRules_append firstOK headOK
  change valid (C.rules (C.choseSecond t)) t = true
  by_cases hb : S.branch r = true
  · let answer : Message := List.ofFn (S.sigma s) ++ T.firstEncode f
    let tail : Transcript := [(answer,[true])] ++ second ++ [(List.ofFn (maskBit a.second b),[])]
    have chron : t = (first++header) ++ tail := by
      simpa [t,first,second,tail,header,answer,f,a,hb,List.append_assoc] using parts
    have branch : C.choseSecond t = true := by
      rw [chron, CopyFormat.choseSecond, r₁eq, List.append_assoc]
      rw [List.getElem?_append_right (by rw [firstLen]; omega)]
      simp [firstLen, header, hb]
    rw [branch, chron, CopyFormat.rules, CopyFormat.remaining]
    refine (completeRules_append prefixOK ?_).2
    have maskOK : completeRules [⟨fun w => w.length == C.outputWidth, List.isEmpty⟩]
        [(List.ofFn (maskBit a.second b),[])] := by
      exact ⟨rfl, by simp [valid,ExchangeRule.accepts,C,copyFormat]⟩
    have ackOK : completeRules [⟨fun w => decide (C.outputWidth ≤ w.length), fun w => w == [true]⟩]
        [(answer,[true])] := by
      exact ⟨rfl, by simp [answer,valid,ExchangeRule.accepts,C,copyFormat]⟩
    simpa [tail,List.append_assoc] using completeRules_append ackOK (completeRules_append secondOK maskOK)
  · have hf : S.branch r = false := Bool.eq_false_iff.mpr hb
    let answer : Message := List.ofFn (S.seed s) ++ [b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn (S.sigma s)))]
    let tail : Transcript := [(answer,[true])] ++ List.replicate (r₂+1) ([],[])
    have chron : t = (first++header) ++ tail := by
      simpa [t,first,tail,header,answer,a,hf,List.append_assoc] using parts
    have branch : C.choseSecond t = false := by
      rw [chron, CopyFormat.choseSecond, r₁eq, List.append_assoc]
      rw [List.getElem?_append_right (by rw [firstLen]; omega)]
      simp [firstLen, header, hf]
    rw [branch, chron, CopyFormat.rules, CopyFormat.remaining]
    refine (completeRules_append prefixOK ?_).2
    have ackOK : completeRules [⟨fun w => w.length == C.seedWidth+1, fun w => w == [true]⟩]
        [(answer,[true])] := by
      exact ⟨rfl, by simp [answer,valid,ExchangeRule.accepts,C,copyFormat]⟩
    have padOK : completeRules (List.replicate (C.secondRounds+1) blank) (List.replicate (r₂+1) ([],[])) := by
      rw [r₂eq]
      exact ⟨by simp, blank_grammar _⟩
    simpa [tail] using completeRules_append ackOK padOK

/-- Run the actual public first-opening verifier before any positive
acknowledgment is recognized in branch two. -/
def openingGate (T : TreeCode H input r₁ r₂ sender receiver) (S : CopySetup H input)
    (t : Transcript) (m : Message) : Bool :=
  if t.length = r₁+2 ∧ (t[r₁+1]?).map Prod.snd = some [true] then
    ((S.parseHeader (r₁ := r₁) t).bind fun head => S.checkedFirst T t head m).isSome
  else true

theorem openingGate_honest (T : TreeCode H input r₁ r₂ sender receiver) (S : CopySetup H input)
    (b : Bool) (s : Bits (S.senderCoins sender)) (r : Bits (S.receiverCoins receiver))
    (i : ℕ) (hi : i < ((S.copyCode T).transcript b s r).length) :
    let t := (S.copyCode T).transcript b s r
    openingGate T S (t.take i) t[i].1 = true := by
  let t := (S.copyCode T).transcript b s r
  have length : (t.take i).length = i :=
    List.length_take.trans (Nat.min_eq_left (show i ≤ t.length from hi.le))
  change openingGate T S (t.take i) t[i].1 = true
  by_cases slot : i = r₁+2
  · subst i
    let a := T.honest (S.senderTreeTape s) (S.receiverTreeTape r)
    let f := T.firstFromTree a.tree
    let first := T.firstWire (T.firstProof f)
    let header : Transcript :=
      [(List.ofFn (maskString a.first (S.sigma s)), List.ofFn (S.key r)),
        (H.targetHash (List.ofFn (S.key r)) (List.ofFn (S.sigma s)),[S.branch r])]
    let ans : Message := if S.branch r then List.ofFn (S.sigma s) ++ T.firstEncode f
      else List.ofFn (S.seed s) ++ [b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn (S.sigma s)))]
    let tail : Transcript := if S.branch r then T.secondWire a.tree ++ [(List.ofFn (maskBit a.second b),[])]
      else List.replicate (r₂+1) ([],[])
    have firstLen : first.length = r₁ := by
      change (T.firstWire _).length = r₁
      rw [(T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)).1, treeLength]
    have headLen : (first++header).length = r₁+2 := by simp [firstLen,header]
    have chron : t = (first++header) ++ (ans,[true]) :: tail := by
      simpa only [t,first,header,tail,ans,a,f,List.append_assoc,List.cons_append,List.nil_append]
        using S.copy_transcript_parts T b s r
    have prior : t.take (r₁+2) = first++header := by
      rw [chron]
      simpa only [headLen] using (List.take_left (l₁ := first++header) (l₂ := (ans,[true])::tail))
    have data : t[r₁+2].1 = ans := by
      have mid : t[r₁+2]? = some (ans,[true]) := by
        rw [chron, List.getElem?_append_right headLen.le, headLen, Nat.sub_self]
        rfl
      rw [List.getElem?_eq_getElem (show r₁+2 < t.length from hi)] at mid
      exact congrArg Prod.fst (Option.some.inj mid)
    have branchWord : ((first++header)[r₁+1]?).map Prod.snd = some [S.branch r] := by
      rw [List.getElem?_append_right (by rw [firstLen]; omega)]
      simp [firstLen,header]
    rw [prior,data,openingGate,headLen,branchWord]
    cases hb : S.branch r
    · simp
    · simpa [ans,hb,first,header,a,f,-List.ofFn_succ] using (S.copy_first_opening_gate T s r).2
  · simp [openingGate,length,slot]

section Grid

open SharedCommitment (Copies)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : ProtocolGrid.KeyWire F) (f : (n : ℕ) → Bits n → Bits (d n))

abbrev scheduled := ProtocolGrid.schedule K f

def shapeAt (n : ℕ) (h : ThresholdParameters.output n 0 < n) (i : Fin ((scheduled K f).componentsPred n+1)) : Shape :=
  ThresholdParameters.tree (d n) (ProtocolGrid.thresholdAt K f n h i) h (Nat.zero_lt_succ _)

theorem grammarAt (n : ℕ) (h : ThresholdParameters.output n 0 < n)
    (i : Fin ((scheduled K f).componentsPred n+1)) (j : Fin ((scheduled K f).repetitionsPred n+1)) :
    NativeGrammar ((scheduled K f).tree n i j) (shapeAt K f n h i) := by
  apply ProtocolGrid.threshold_induction K f n h i j
    (fun θ _ _ _ _ _ _ T => NativeGrammar T (ThresholdParameters.tree (d n) θ h (Nat.zero_lt_succ _)))
  intro θ
  exact normalGrammar (f n) h (K.target n) ToeplitzMask.bitHash θ

private def localNext (n : ℕ) (h : ThresholdParameters.output n 0 < n)
    (i : Fin ((scheduled K f).copies.count n)) (localTrace : Transcript) : ExchangeRule :=
  let T := scheduled K f
  let copy := T.copies.pair n i
  let F := shapeAt K f n h copy.1
  let format := copyFormat F (T.setup n)
  let step := format.next localTrace
  ⟨fun m => step.senderOK m && openingGate (T.tree n copy.1 copy.2) (T.setup n) localTrace m,
    step.replyOK⟩

private def direct : ExchangeRule := ⟨fun b => b.length == 1,List.isEmpty⟩

private def next (n : ℕ) (t : Transcript) : ExchangeRule :=
  if h : ThresholdParameters.output n 0 < n then
    let C := (scheduled K f).copies
    let i := t.length / C.span n
    if validIndex : i < C.count n then localNext K f n h ⟨i,validIndex⟩ (C.readCopy n t ⟨i,validIndex⟩)
    else reject
  else
    if t.isEmpty then direct else reject

/-- Abort state is completely determined by already observed public
exchanges. Invalid prover words are detected before a receiver reply. -/
def rule : PublicStop.Rule where
  senderOK n t m := (next K f n t).senderOK m
  replyOK n t _ r := (next K f n t).replyOK r

private theorem next_copy (n : ℕ) (h : ThresholdParameters.output n 0 < n)
    (i : Fin ((scheduled K f).copies.count n)) (t u : Transcript)
    (before : t.length = i.val * (scheduled K f).copies.span n)
    (inside : u.length < (scheduled K f).copies.span n) :
    next K f n (t++u) = localNext K f n h i u := by
  let C := (scheduled K f).copies
  have positive : 0 < C.span n := Nat.zero_lt_succ _
  have index : (t++u).length / C.span n = i.val := by
    rw [List.length_append,before,Nat.mul_comm i.val,Nat.mul_add_div positive,Nat.div_eq_of_lt inside,Nat.add_zero]
  have selected : C.readCopy n (t++u) i = u := by
    unfold Copies.readCopy
    rw [← before,List.drop_append,List.drop_length,Nat.sub_self,List.drop_zero,List.nil_append]
    exact List.take_of_length_le inside.le
  unfold next
  rw [dite_eq_left h]
  change (if q : (t++u).length / C.span n < C.count n then
    localNext K f n h ⟨(t++u).length/C.span n,q⟩ (C.readCopy n (t++u) ⟨(t++u).length/C.span n,q⟩)
    else reject) = _
  rw [index,dite_eq_left i.isLt,selected]

/-- At the digest exchange the public grammar accepts exactly one receiver
bit, independently of the sender word or any earlier accepted exchange. -/
theorem branch_reply_width (n : ℕ) (normal : (scheduled K f).normal n = true)
    (i : Fin ((scheduled K f).copies.count n)) (t : Transcript)
    (atAnswer : t.length = i.val * (scheduled K f).copies.span n + (scheduled K f).firstRounds n + 1)
    (m r : Message) : (rule K f).replyOK n t m r = (r.length == 1) := by
  let T := scheduled K f
  have h := (ProtocolGrid.normal_iff K f n).mp normal
  let off := i.val * T.copies.span n
  let pre := t.take off
  let tail := t.drop off
  have time : t.length = off + T.firstRounds n + 1 := atAnswer
  have before : pre.length = off := by
    rw [List.length_take, Nat.min_eq_left (show off ≤ t.length by omega)]
  have len : tail.length = T.firstRounds n + 1 := by
    rw [List.length_drop]
    omega
  have room : tail.length < T.copies.span n := by
    change tail.length < T.firstRounds n + 3 + T.secondRounds n + 1
    omega
  have split : pre ++ tail = t := List.take_append_drop _ _
  change (next K f n t).replyOK r = _
  rw [← split, next_copy K f n h i pre tail before room]
  let pair := T.copies.pair n i
  let format := copyFormat (shapeAt K f n h pair.1) (T.setup n)
  change (format.next tail).replyOK r = _
  have first : format.firstRounds = T.firstRounds n := (grammarAt K f n h pair.1 pair.2).1.1
  have atDigest : tail.length = format.firstRounds + 1 := len.trans (congrArg (· + 1) first.symm)
  have within : format.firstRounds+1 < format.openerPrefix.length := by
    rw [CopyFormat.openerPrefix_length]
    omega
  have phase : (phaseRules format.first).length = format.firstRounds := phaseRules_length _
  unfold CopyFormat.next atExchange CopyFormat.rules
  rw [atDigest, List.getElem?_append_left within, CopyFormat.openerPrefix,
    List.getElem?_append_right (by rw [phase]; omega), phase, Nat.add_sub_cancel_left]
  rfl

theorem reject_empty_branch_reply (n : ℕ) (normal : (scheduled K f).normal n = true)
    (i : Fin ((scheduled K f).copies.count n)) (t : Transcript)
    (atAnswer : t.length = i.val * (scheduled K f).copies.span n + (scheduled K f).firstRounds n + 1)
    (m : Message) : (rule K f).valid n (t ++ [(m,[])]) = false := by
  rw [PublicStop.Rule.valid_snoc, branch_reply_width K f n normal i t atAnswer m []]
  simp

private theorem local_honest (n : ℕ) (h : ThresholdParameters.output n 0 < n)
    (i : Fin ((scheduled K f).copies.count n)) (b : Bool)
    (s : Bits ((scheduled K f).copies.senderCoins n)) (r : Bits ((scheduled K f).copies.receiverCoins n))
    (k : ℕ) (hk : k < ((scheduled K f).copies.block n b s r i).length) :
    let block := (scheduled K f).copies.block n b s r i
    (localNext K f n h i (block.take k)).accepts block[k] = true := by
  let T := scheduled K f
  let c := T.copies.pair n i
  let F := shapeAt K f n h c.1
  let tree := T.tree n c.1 c.2
  let S := T.setup n
  let block := T.copies.block n b s r i
  have grammar : NativeGrammar tree F := grammarAt K f n h c.1 c.2
  have hv : valid ((copyFormat F S).rules ((copyFormat F S).choseSecond block)) block = true :=
    honest_copy tree F grammar S _ _ _
  have shapeCheck := CopyFormat.valid_slot (copyFormat F S) block hv k hk
  have opening := openingGate_honest tree S (T.copies.share n b s i) (T.copies.senderTape n s i)
    (T.copies.receiverTape n r i) k hk
  change (((copyFormat F S).next (block.take k)).senderOK block[k].1 &&
    openingGate tree S (block.take k) block[k].1 && ((copyFormat F S).next (block.take k)).replyOK block[k].2) = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp shapeCheck).1,opening⟩,(Bool.and_eq_true_iff.mp shapeCheck).2⟩

private theorem scan_slots (R : PublicStop.Rule) (n : ℕ) (prior block : Transcript)
    (ok : ∀ (k : ℕ) (hk : k < block.length),
      R.senderOK n (prior++block.take k) block[k].1 = true ∧
      R.replyOK n (prior++block.take k) block[k].1 block[k].2 = true) :
    R.scan n prior block = true := by
  have checked (k : ℕ) (bound : k ≤ block.length) : R.scan n prior (block.take k) = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk : k < block.length := bound
      obtain ⟨m,r⟩ := block[k]
      have h := ok k hk
      rw [List.take_succ_eq_append_getElem hk, R.scan_append, ih hk.le]
      simpa [PublicStop.Rule.scan] using Bool.and_eq_true_iff.mpr h
  simpa using checked block.length le_rfl

private theorem valid_completed (n : ℕ) (h : ThresholdParameters.output n 0 < n) (b : Bool)
    (s : Bits ((scheduled K f).copies.senderCoins n)) (r : Bits ((scheduled K f).copies.receiverCoins n))
    (j : ℕ) (within : j ≤ (scheduled K f).copies.count n) :
    (rule K f).valid n ((scheduled K f).copies.completed n b s r j) = true := by
  let C := (scheduled K f).copies
  induction j with
  | zero => rfl
  | succ j ih =>
    have hi : j < C.count n := within
    let i : Fin (C.count n) := ⟨j,hi⟩
    change (rule K f).valid n (C.completed n b s r (i.val+1)) = true
    rw [C.completed_succ n b s r i, PublicStop.Rule.valid_append, ih hi.le, Bool.true_and]
    let prior := C.completed n b s r i.val
    let block := C.block n b s r i
    have before : prior.length = i.val * C.span n := C.completed_length n b s r _ hi.le
    have size : block.length = C.span n := (C.selectedCode n i).transcript_length _ _ _
    apply scan_slots _ _ _ _
    intro k hk
    have inside : (block.take k).length < C.span n := by
      rw [List.length_take, size, Nat.min_eq_left (hk.le.trans_eq size)]
      exact hk.trans_eq size
    have go : next K f n (prior++block.take k) = localNext K f n h i (block.take k) :=
      next_copy K f n h i prior (block.take k) before inside
    have accepted := local_honest K f n h i b s r k hk
    change (next K f n (prior++block.take k)).senderOK block[k].1 = true ∧
      (next K f n (prior++block.take k)).replyOK block[k].2 = true
    rw [go]
    exact Bool.and_eq_true_iff.mp accepted

/-- Every honest copy and every honest fallback passes the actual public
abort grammar used by the guarded protocol. -/
theorem honestValid (n : ℕ) (b : Bool) (s : Bits ((scheduled K f).copies.protocol.senderCoins n))
    (r : Bits ((scheduled K f).copies.protocol.receiverCoins n)) :
    (rule K f).valid n ((scheduled K f).copies.protocol.honestTranscript n b s r) = true := by
  by_cases h : ThresholdParameters.output n 0 < n
  · have normal : ((scheduled K f).copies.normal n) = true := (ProtocolGrid.normal_iff K f n).mpr h
    rw [((scheduled K f).copies).honest_normal n b s r normal]
    exact valid_completed K f n h b s r _ le_rfl
  · have no : ((scheduled K f).copies.normal n) = false := decide_eq_false h
    simp [BitProtocol.honestTranscript, SharedCommitment.Copies.protocol,no,PublicStop.Rule.valid,
      PublicStop.Rule.scan,rule,next,h,direct]

private theorem regular_hasSource (widths : ℕ → NodeSpec × NodeSpec) (depth start : ℕ) :
    ∃ j, j ∈ firstSources (Shape.regular widths depth start) := by
  induction depth generalizing start with
  | zero => exact ⟨(start,(widths 0).1),by simp [Shape.regular,firstSources]⟩
  | succ n ih =>
    let i : Fin 7 := 0
    obtain ⟨j,hj⟩ := ih (start+1+i.val*subtreeSize n)
    refine ⟨j,?_⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩,hj⟩

private theorem hasSource (n : ℕ) (h : ThresholdParameters.output n 0 < n)
    (i : Fin ((scheduled K f).componentsPred n+1)) : ∃ j, j ∈ firstSources (shapeAt K f n h i) := by
  let a : Fin (ProtocolGrid.rootPred F n+1) := 0
  let widths := ThresholdParameters.widths (d n) (ProtocolGrid.thresholdAt K f n h i) h
  obtain ⟨j,hj⟩ := regular_hasSource widths (ThresholdParameters.depth n) (1+a.val*subtreeSize (ThresholdParameters.depth n))
  exact ⟨j,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,hj⟩⟩

private theorem localEmptyRejected (n : ℕ) (h : ThresholdParameters.output n 0 < n)
    (i : Fin ((scheduled K f).copies.count n)) : (localNext K f n h i []).replyOK [] = false := by
  let T := scheduled K f
  let F := shapeAt K f n h (T.copies.pair n i).1
  obtain ⟨entry,member⟩ := hasSource K f n h (T.copies.pair n i).1
  cases hv : firstSources F with
  | nil => rw [show firstSources F = [] from hv] at member; contradiction
  | cons head jobs =>
    obtain ⟨id,N⟩ := head
    have positive : 0 < N.challenges := Nat.sub_pos_of_lt N.outputFit
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    change ((copyFormat F (T.setup n)).next []).replyOK [] = false
    unfold CopyFormat.next CopyFormat.rules CopyFormat.openerPrefix
    simp [copyFormat,hv,phaseRules,rowRules,hj,atExchange,decodeRow]

/-- The old empty-initial-row acceptance is rejected by the actual public
guard, with the failed exchange preserved at every later length. -/
theorem reject_initial_empty (n : ℕ) (later : Transcript) :
    (rule K f).valid n (([],[]) :: later) = false := by
  have bad : (rule K f).valid n [([],[])] = false := by
    by_cases h : ThresholdParameters.output n 0 < n
    · let C := (scheduled K f).copies
      let i : Fin (C.count n) := ⟨0,by unfold Copies.count; positivity⟩
      have nextEq : next K f n [] = localNext K f n h i [] := by
        exact next_copy K f n h i [] [] (by simp [i]) (Nat.zero_lt_succ _)
      simp [PublicStop.Rule.valid, PublicStop.Rule.scan, rule, nextEq, localEmptyRejected K f n h i]
    · simp [PublicStop.Rule.valid, PublicStop.Rule.scan, rule, next, h, direct]
  change (rule K f).valid n ([([],[])] ++ later) = false
  rw [PublicStop.Rule.valid_append,bad]
  rfl

end Grid

end

end OwfCommit.ExchangeGrammar
