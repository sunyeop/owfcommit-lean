import OwfCommit.Commitment.PrefixHiding
import OwfCommit.Commitment.SourceHiding
import OwfCommit.Binding.MembershipTape

/-! Recover the selected source and subtree membership from the public first
opening. -/
namespace OwfCommit.OpeningMembership

open ClassicalInteraction InteractiveHashing NativeHonestTree TwoPhaseCommitment
open ThresholdParameters PrefixHiding TwoPhaseReplay MembershipTape
open scoped Classical

noncomputable section

private theorem sequence_ofFn {X : Type} {arity : ℕ} (f : Fin arity → Option X)
    {xs : List X} (h : (List.ofFn f).mapM id = some xs) :
    ∃ out : Fin arity → X, xs = List.ofFn out ∧ ∀ i, f i = some (out i) := by
  induction arity generalizing xs with
  | zero =>
    have empty : xs = [] := by simpa using h.symm
    exact ⟨Fin.elim0, empty, fun i => Fin.elim0 i⟩
  | succ arity ih =>
    rw [List.ofFn_succ, List.mapM_cons] at h
    cases head : f 0 with
    | none => simp [head] at h
    | some x =>
      cases tail : (List.ofFn (fun i : Fin arity => f i.succ)).mapM id with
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

/-- An opening emitted from a native completion reveals exactly the image
of each source tape, in the order fixed by the public tree. -/
theorem firstOpening_imagesMatch (im : Message → Message) (log : List Done) {T : TwoPhaseTape}
    {F : FirstTree} (h : T.firstOpening im log = some F) : T.imagesMatch im F = true := by
  induction T generalizing F with
  | source id x a b =>
    cases root : log.find? (fun done => done.id == id) with
    | none => simp [TwoPhaseTape.firstOpening, root] at h
    | some r =>
      simp [TwoPhaseTape.firstOpening, root] at h
      subst F
      simp [TwoPhaseTape.imagesMatch]
  | parent id a b arity ch ih =>
    cases root : log.find? (fun done => done.id == id) with
    | none => simp [TwoPhaseTape.firstOpening, root] at h
    | some r =>
      cases sub : (List.ofFn (fun i => (ch i).firstOpening im log)).mapM (fun o => o) with
      | none => simp [TwoPhaseTape.firstOpening, root, sub] at h
      | some xs =>
        obtain ⟨out, rfl, each⟩ := sequence_ofFn _ sub
        have output : (TwoPhaseTape.parent id a b arity ch).firstOpening im log =
            some (FirstTree.parent r.record arity out) := by
          simp [TwoPhaseTape.firstOpening, root, sub]
        rw [output, Option.some.injEq] at h
        subst F
        simp [TwoPhaseTape.imagesMatch, fun i => ih i (each i)]

theorem programFirstOpen_imagesMatch {input sender receiver : ℕ} (P : Program input sender receiver)
    (H : HonestOpening.Primitives) (x : Bits sender) (p : Transcript) {F : FirstTree}
    (h : TreeOpeningCodec.firstDecode (P.firstOpen H Codecs.canonical x p) = some F) :
    (P.tape x).imagesMatch H.image F = true := by
  unfold Program.firstOpen at h
  cases complete : completion (P.firstJobs H x) p with
  | none => simp [complete, TreeOpeningCodec.firstDecode, TreeOpeningCodec.readFirst, TreeOpeningCodec.finish] at h
  | some log =>
    cases opened : (P.tape x).firstOpening H.image log with
    | none => simp [complete, opened, TreeOpeningCodec.firstDecode, TreeOpeningCodec.readFirst, TreeOpeningCodec.finish] at h
    | some U =>
      have same : U = F := by simpa [complete, opened, Codecs.canonical] using h
      subst F
      exact firstOpening_imagesMatch _ log opened

section Checkpoint

variable {H : HonestOpening.Primitives} {input r₁ r₂ sender receiver : ℕ}
  {messages : Finset Message} (Q : ReplyPolicy messages) (S : CopySetup H input)
  (T : TreeCode H input r₁ r₂ sender receiver)

private theorem checkedFirst_suffix {p : Transcript} {head : CopySetup.Header input S.keyWidth}
    {σ σ' : Bits (input+1)} {w : Message} {F : T.First}
    (checked : S.checkedFirst T p head (List.ofFn σ ++ w) = some (σ',F)) :
    T.firstDecode w = some F := by
  have take : GraphWire.takeExact (input+1) (List.ofFn σ ++ w) = some (List.ofFn σ,w) := by
    simpa only [List.length_ofFn] using GraphWire.takeExact_append (List.ofFn σ) w
  cases parsed : T.firstDecode w with
  | none => simp [-List.ofFn_succ, CopySetup.checkedFirst, take, parsed] at checked
  | some U =>
    simp [-List.ofFn_succ, CopySetup.checkedFirst, take, parsed] at checked
    exact congrArg some checked.2.2

private theorem prefix_length {messages : Finset Message} (Q : ReplyPolicy messages)
    (send : Transcript → Message) (k : ℕ) (p : Transcript) (path : ReplyPath (↥messages) k) :
    (weightedPrefix Q send k p path).2 = 0 ∨
      (weightedPrefix Q send k p path).1.length = p.length + k := by
  induction k generalizing p with
  | zero => exact Or.inr (by simp [weightedPrefix])
  | succ k ih =>
    change Option (↥messages × ReplyPath (↥messages) k) at path
    rcases path with _ | ⟨a, path⟩
    · exact Or.inl rfl
    · obtain zero | len := ih (p ++ [(send p,a.val)]) path
      · left
        simp [weightedPrefix, zero]
      · right
        simp only [weightedPrefix] at len ⊢
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using len

/-- Positive original mass at the measured checkpoint supplies a recorded
first opening, and the tree is the decoding of the actual sender's word. -/
theorem checkpoint_decoded (a : Raw S (messages := messages) (r₁ := r₁) (sender := sender))
    (positive : 0 < (firstCheckpoint Q S T a).2) :
    let p := weightedPrefix Q (T.firstSend (S.senderTreeTape a.1)) r₁ [] a.2.1
    ∃ σ F, S.recordedFirst T (firstCheckpoint Q S T a).1 = some (σ,F) ∧
      T.firstDecode (T.firstOpen (S.senderTreeTape a.1) p.1) = some F := by
  dsimp only
  have existsOpen : (S.recordedFirst T (firstCheckpoint Q S T a).1).isSome := by
    by_contra absent
    simp only [firstCheckpoint] at absent
    simp only [firstCheckpoint, absent, Bool.false_eq_true, and_false, ite_false, lt_self_iff_false] at positive
  obtain ⟨opened, hopened⟩ := Option.isSome_iff_exists.mp existsOpen
  obtain ⟨σ,F⟩ := opened
  refine ⟨σ,F,hopened,?_⟩
  let p := (weightedPrefix Q (T.firstSend (S.senderTreeTape a.1)) r₁ [] a.2.1).1
  let m := maskWire T (S.sigma a.1) (S.senderTreeTape a.1) p
  let y := hashWire S (S.sigma a.1) a.2.2.1.val
  let w := List.ofFn (S.sigma a.1) ++ T.firstOpen (S.senderTreeTape a.1) p
  let t := p ++ [(m,a.2.2.1.val),(y,a.2.2.2.1.val),(w,a.2.2.2.2.val)]
  have ht : (firstCheckpoint Q S T a).1 = t := by simp only [firstCheckpoint, t, p, m, y, w, List.append_assoc, List.cons_append, List.nil_append]
  rw [ht] at hopened
  have hp : p.length = r₁ := by
    obtain zero | len := prefix_length Q (T.firstSend (S.senderTreeTape a.1)) r₁ [] a.2.1
    · simp only [firstCheckpoint, zero, zero_mul, ite_self, lt_self_iff_false] at positive
    · simpa only [p, List.length_nil, zero_add] using len
  have tail : (t.drop r₁).drop 2 = [(w,a.2.2.2.2.val)] := by
    calc
      _ = (t.drop p.length).drop 2 := congrArg (fun j => (t.drop j).drop 2) hp.symm
      _ = _ := by simp [t]
  cases parsed : S.parseHeader (r₁ := r₁) t with
  | none => simp [CopySetup.recordedFirst, parsed] at hopened
  | some head =>
    cases branch : head.second
    · simp [CopySetup.recordedFirst, parsed, branch] at hopened
    · refine checkedFirst_suffix S T (σ := S.sigma a.1) (σ' := σ) (w := T.firstOpen (S.senderTreeTape a.1) p)
        (p := t) (head := head) ?_
      generalize reply : a.2.2.2.2.val = ack at tail
      rcases ack with _ | ⟨b, _ | ⟨b', rest⟩⟩
      · simp [CopySetup.recordedFirst, parsed, tail] at hopened
      · cases b
        · simp [CopySetup.recordedFirst, parsed, tail] at hopened
        · simpa [CopySetup.recordedFirst, parsed, branch, tail, w] using hopened
      · simp [CopySetup.recordedFirst, parsed, tail] at hopened

end Checkpoint

/-- Regular seven-ary native tapes with legal zero padding at every source. -/
inductive PaddedRegular (n d : ℕ) : ℕ → TwoPhaseTape → Prop where
  | source (id : ℕ) (x : Bits n) (p q : NodeTape) :
    PaddedRegular n d 0 (.source id (pad (inputWidth n d) x) p q)
  | parent {h : ℕ} (id : ℕ) (p q : NodeTape) (ch : Fin 7 → TwoPhaseTape)
      (legal : ∀ i, PaddedRegular n d h (ch i)) : PaddedRegular n d (h+1) (.parent id p q 7 ch)

private def member (s : Overlap.Level) (second : Bool) : s.Carrier → Bool :=
  if second then s.second else s.first

/-- Read the source membership using the disclosed image word. -/
def sourceMember {n d : ℕ} (f : Bits n → Bits d) (bucket : ℕ) (second : Bool) : FirstTree → Bool
  | .leaf _ w =>
    match decodeBits d (w.take d) with
    | none => false
    | some y => if second then decide (1 / (2 : ℝ)^bucket ≤ SourceBucket.imageMass f y)
      else decide (bucket = 1 ∨ SourceBucket.imageMass f y < 1 / (2 : ℝ)^(bucket-1))
  | .parent .. => false

private def openingChildren (arity : ℕ) (read : FirstTree → Bool) : FirstTree → Fin arity → Bool
  | .leaf .. => fun _ => false
  | .parent _ a child => if same : arity = a then fun i => read (child (Fin.cast same i)) else fun _ => false

/-- The threshold at a parent counts the recognizable marks of the seven
children in the public opening. -/
def parentMember (second : Bool) (j : Fin 7) (read : FirstTree → Bool) (F : FirstTree) : Bool :=
  let marks := openingChildren 7 read F
  if second then Overlap.parentSecond id j marks else Overlap.parentFirst id j marks

def followMember (second : Bool) (read : FirstTree → Bool) : List (Fin 7) → FirstTree → Bool
  | [] => read
  | j::js => followMember second (parentMember second j read) js

private def Recognizes {n d h : ℕ} {s : Overlap.Level} (f : Bits n → Bits d) (second : Bool)
    (R : Reading n d s h) (read : FirstTree → Bool) : Prop :=
  ∀ T F, PaddedRegular n d h T → T.imagesMatch (image f) F = true →
    read F = member s second (R.read T)

private theorem source_recognizes {n d : ℕ} (f : Bits n → Bits d) (bucket : ℕ) (second : Bool) :
    Recognizes f second (base f bucket) (sourceMember f bucket second) := by
  intro T F regular same
  cases regular with
  | source id x p q =>
    cases F with
    | parent => simp [TwoPhaseTape.imagesMatch] at same
    | leaf rec w =>
      have word : image f (pad (inputWidth n d) x) = w := by simpa [TwoPhaseTape.imagesMatch] using same
      subst w
      rw [image_pad]
      have take : (pad (inputWidth n d) (f x)).take d = List.ofFn (f x) := by
        simpa only [pad, List.length_ofFn] using List.take_left (l₁ := List.ofFn (f x))
          (l₂ := List.replicate (inputWidth n d - d) false)
      change sourceMember f bucket second _ = member (Overlap.sourceLevel f bucket) second
        (sourceInput n (.source id (pad (inputWidth n d) x) p q))
      rw [sourceInput_pad]
      cases second <;> simp [sourceMember, take, member, Overlap.sourceLevel, SourceBucket.first, SourceBucket.second]

private theorem parent_recognizes {n d h : ℕ} {s : Overlap.Level} {f : Bits n → Bits d} {second : Bool}
    {R : Reading n d s h} {read : FirstTree → Bool} (ok : Recognizes f second R read) (j : Fin 7) :
    Recognizes f second (R.parent j) (parentMember second j read) := by
  intro T F regular same
  cases regular with
  | parent id p q ch legal =>
    cases F with
    | leaf => simp [TwoPhaseTape.imagesMatch] at same
    | parent rec arity out =>
      have ar : 7 = arity := by
        by_contra neq
        simp [TwoPhaseTape.imagesMatch, neq] at same
      subst arity
      have subs : ∀ i, (ch i).imagesMatch (image f) (out i) = true := by
        intro i
        have all : (List.ofFn fun i => (ch i).imagesMatch (image f) (out i)).all _root_.id = true := by
          simpa only [TwoPhaseTape.imagesMatch, dite_true, Fin.cast_refl, id_eq] using same
        exact List.all_eq_true.mp all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      have marks : (fun i => read (out i)) = fun i => member s second (R.read (ch i)) :=
        funext fun i => ok _ _ (legal i) (subs i)
      simp only [parentMember, openingChildren, Fin.cast_refl, id_eq]
      rw [marks]
      cases second <;> simp [member, Overlap.Level.parent, Reading.parent, children,
        Overlap.parentFirst, Overlap.parentSecond, Overlap.tupleCount]

private theorem recognizes_reheight {n d h h' : ℕ} {s : Overlap.Level} {f : Bits n → Bits d} {second : Bool}
    {R : Reading n d s h} {read : FirstTree → Bool} (ok : Recognizes f second R read) (eq : h = h') :
    Recognizes f second (R.reheight eq) read := by
  cases eq
  exact ok

private theorem follow_recognizes {n d h : ℕ} {s : Overlap.Level} {f : Bits n → Bits d} {second : Bool}
    {R : Reading n d s h} {read : FirstTree → Bool} (ok : Recognizes f second R read) (js : List (Fin 7)) :
    Recognizes f second (R.follow js) (followMember second read js) := by
  induction js generalizing h s read with
  | nil => exact ok
  | cons j js ih =>
    exact recognizes_reheight (ih (parent_recognizes ok j)) _

def childMember {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (second : Bool) : FirstTree → Bool :=
  followMember second (sourceMember f A.bucket second) A.thresholds

theorem childMember_recognizes {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (second : Bool) {T : TwoPhaseTape} {F : FirstTree} (legal : PaddedRegular n d (depth n) T)
    (same : T.imagesMatch (image f) F = true) :
    childMember A second F = ChildLaw.mark A second ((selectedReading A).read T) := by
  have h := follow_recognizes (source_recognizes f A.bucket second) A.thresholds
  exact (recognizes_reheight h (by simp only [Nat.zero_add, A.length_eq])) T F legal same

/-- The ordered pattern of the root's child memberships, read from the
first opening alone. No seed or hidden preimage enters this readout. -/
def rootPattern {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (second : Bool) (N : ℕ) : FirstTree → Fin N → Bool :=
  openingChildren N (childMember A second)

theorem rootPattern_recognizes {n d N : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (second : Bool) (id : ℕ) (p q : NodeTape) (ch : Fin N → TwoPhaseTape) {F : FirstTree}
    (legal : ∀ i, PaddedRegular n d (depth n) (ch i))
    (same : (TwoPhaseTape.parent id p q N ch).imagesMatch (image f) F = true) :
    rootPattern A second N F = fun i => ChildLaw.mark A second
      (children N (selectedReading A).fallback (selectedReading A).read (.parent id p q N ch) i) := by
  cases F with
  | leaf => simp [TwoPhaseTape.imagesMatch] at same
  | parent rec arity out =>
    have ar : N = arity := by
      by_contra neq
      simp [TwoPhaseTape.imagesMatch, neq] at same
    subst arity
    have subs : ∀ i, (ch i).imagesMatch (image f) (out i) = true := by
      simpa [TwoPhaseTape.imagesMatch] using same
    funext i
    simpa [rootPattern, openingChildren, children] using childMember_recognizes A second (legal i) (subs i)

open NativeTape (Reader)

private abbrev sourceCode (n d : ℕ) : Bits n → Message := pad (inputWidth n d)

private theorem regularReader_padded (n d height id : ℕ) (w : ℕ → NodeSpec × NodeSpec)
    (t : Bits (Reader.tree (sourceCode n d) (Shape.regular w height id)).width) :
    PaddedRegular n d height ((Reader.tree (sourceCode n d) (Shape.regular w height id)).read t) := by
  induction height generalizing id with
  | zero =>
    exact PaddedRegular.source _ _ _ _
  | succ height ih =>
    let each (i : Fin 7) := Reader.tree (sourceCode n d) (Shape.regular w height (id + 1 + i.val * subtreeSize height))
    let ch := Reader.vec 7 each
    let seed := (Reader.seed (w (height+1)).1).pair (Reader.seed (w (height+1)).2)
    let value := (ch.pair seed).read t
    change PaddedRegular n d (height+1) (.parent id value.2.1 value.2.2 7 value.1)
    apply PaddedRegular.parent
    exact Reader.vec_all each (fun _ => PaddedRegular n d height) (fun _ bits => ih _ bits)
      ((splitTape ch.width seed.width t).1)

private abbrev selectedShape {n d N : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (normal : output n 0 < n) (hN : 0 < N) : Shape := tree d (selected A N) normal hN

private abbrev selectedSender {n d N : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (normal : output n 0 < n) (hN : 0 < N) := Reader.sender (sourceCode n d) (selectedShape A normal hN) N

theorem senderReader_recognizes {n d N : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (normal : output n 0 < n) (hN : 0 < N) (second : Bool) (t : Bits (selectedSender A normal hN).width)
    {F : FirstTree} (same : ((selectedSender A normal hN).read t).1.imagesMatch (image f) F = true) :
    rootPattern A second N F = fun i => ChildLaw.mark A second
      (children N (selectedReading A).fallback (selectedReading A).read ((selectedSender A normal hN).read t).1 i) := by
  let θ := selected A N
  let ws := widths d θ normal
  let each (i : Fin N) := Reader.tree (sourceCode n d) (Shape.regular ws (depth n) (1 + i.val * subtreeSize (depth n)))
  let ch := Reader.vec N each
  let seed := (Reader.seed (rootSpec n N θ.2.2 hN false)).pair (Reader.seed (rootSpec n N θ.2.2 hN true))
  let root := ch.pair seed
  let pads := (Reader.bits N).pair (Reader.bits N)
  let core := (splitTape root.width pads.width t).1
  let value := root.read core
  change (TwoPhaseTape.parent 0 value.2.1 value.2.2 N value.1).imagesMatch (image f) F = true at same
  apply rootPattern_recognizes A second 0 value.2.1 value.2.2 value.1 _ same
  exact Reader.vec_all each (fun _ => PaddedRegular n d (depth n))
    (fun _ bits => regularReader_padded n d (depth n) _ ws bits)
    ((splitTape ch.width seed.width core).1)

theorem nativeTape_recognizes {d : ℕ → ℕ} {G : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire G)
    (f : FunctionFamily d) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))
    (second : Bool) (s : Bits (((ProtocolGrid.schedule K f).setup n).senderCoins ((ProtocolGrid.schedule K f).treeSender n)))
    {F : FirstTree} (same : (nativeTape K f normal A s).imagesMatch (image (f n)) F = true) :
    rootPattern A second ((ProtocolGrid.schedule K f).inputPred n+1) F = pattern K f normal A second s :=
  senderReader_recognizes A normal (Nat.zero_lt_succ _) second _ same

end
end OwfCommit.OpeningMembership
