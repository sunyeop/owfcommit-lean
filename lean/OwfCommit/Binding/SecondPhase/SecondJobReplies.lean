import OwfCommit.Binding.PastCoins
import OwfCommit.Binding.SecondPhase.SecondJobGuard
import OwfCommit.Trees.NativeRecordingTree

/-! The selected branch-two receiver reads its original second-phase job table. -/
namespace OwfCommit.SecondJobReplies

open NativeTape.Reader NativeHonestTree NativeTreeProtocol InteractiveHashing
open TwoPhaseCommitment ProtocolGrid ThresholdParameters KeyInjection PrivateStopping
open scoped Classical
open private OwfCommit.NativeRecordingTree.recordedFirst_take from OwfCommit.Trees.NativeRecordingTree
noncomputable section

private def secondRows {r : ℕ} (s : Shape) (fits : (receiver s).width ≤ r) (coins : Bits r) : RowTape :=
  ((receiver s).read (prefixBits fits coins)).2

private def FixedSecond {H input a b u r : _} (s : Shape) (T : TreeCode H input a b u r) : Prop :=
  ∀ (fits : (receiver s).width ≤ r) (coins : Bits r) (first : T.First) (t : Transcript) (m : Message),
    T.secondReply coins first t m = fixedReply (repliesTo (secondRows s fits coins) (secondOrder s)) t m

private theorem fixedSecond_changeRounds {H input a b a' b' u r : _} (s : Shape) (ha : a = a') (hb : b = b')
    (T : TreeCode H input a b u r) (fixed : FixedSecond s T) :
    FixedSecond s (ha ▸ hb ▸ T : TreeCode H input a' b' u r) := by
  cases ha
  cases hb
  exact fixed

private theorem normal_fixedSecond {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    FixedSecond (tree d θ h (Nat.zero_lt_succ _)) (normalCode f h target mask θ) := by
  unfold normalCode
  apply fixedSecond_changeRounds
  intro fits coins first t m
  rfl

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (schedule K f).normal n = true)

private abbrev A := schedule K f
variable (i : Fin ((A K f).copies.count n))
private abbrev shape := SourceCompletion.shape K f n normal i
private abbrev fit := (normal_iff K f n).mp normal
private abbrev off := i.val * (A K f).copies.span n

private abbrev selected := (A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2

private theorem selected_fixedSecond : FixedSecond (shape K f n normal i) (selected K f n i) :=
  threshold_induction K f n (fit K f n normal) _ _
    (fun θ {_ _ _ _ _ _} T => FixedSecond (tree (d n) θ (fit K f n normal) (Nat.zero_lt_succ _)) T)
    (normal_fixedSecond (f n) (fit K f n normal) (K.target n) ToeplitzMask.bitHash)

private theorem receiver_fits : (receiver (shape K f n normal i)).width ≤ (A K f).treeReceiver n := by
  let h := fit K f n normal
  let θ := thresholdAt K f n h ((A K f).copies.pair n i).1
  have common := (ProtocolGrid.receiverWidth_eq K f n h).symm
  rw [ProtocolGrid.inputPred_eq K f n] at common
  exact ((clock_width_agreement (d := d n) θ (firstVariant h) h (Nat.zero_lt_succ _)).2.2.trans common).le

/-- The new second rows on this fixed receiver tape, obtained by the same
reader as the scheduled tree code. -/
def rowTable (r : Tape (A K f) n) : RowTape :=
  secondRows (shape K f n normal i) (receiver_fits K f n normal i)
    (((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n r i))

/-- The table uses exactly the suffix starting at the existing first-phase
coin cut for the selected copy. -/
theorem rowTable_suffix (r : Tape (A K f) n) :
    let jobs := secondOrder (shape K f n normal i)
    let coins := prefixBits (receiver_fits K f n normal i)
      (((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n r i))
    rowTable K f n normal i r =
      (table jobs).read ((splitTape (PastCoins.firstWidth K f n normal i) (table jobs).width coins).2) := rfl

def words (r : Tape (A K f) n) : List Message :=
  repliesTo (rowTable K f n normal i r) (secondOrder (shape K f n normal i))

/-- The program's private sender tape does not change the receiver's
scheduled second replies. -/
theorem program_words (r : Tape (A K f) n) (width : ℕ)
    (code : Bits n → Message) (a : Bits (sender code (shape K f n normal i) (width+1)).width) :
    let s := shape K f n normal i
    let coins := prefixBits (receiver_fits K f n normal i)
      (((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n r i))
    let P := program code s width
    replies (P.rowsSecond coins) (P.secondJobs a) = words K f n normal i r := by
  dsimp only
  exact (program_replies code (shape K f n normal i) width ((A K f).primitives n) a _).2

/-- The first second-phase row follows the checked opening and ACK. -/
abbrev start : ℕ := SecondJobGuard.start K f n i []

def recorded (t : Transcript) :=
  ((A K f).setup n).recordedFirst (selected K f n i) ((A K f).copies.readCopy n t i)

/-- This checks the recorded branch, opening, and positive acknowledgment,
using the same decoder as the receiver. -/
def acknowledged (t : Transcript) : Bool :=
  (((A K f).setup n).recordedFirst (selected K f n i) ((A K f).copies.readCopy n t i)).isSome

/-- The opening check uses only the history through the ACK. -/
theorem recorded_atCut (t : Transcript) :
    recorded K f n i (t.take (start K f n i)) = recorded K f n i t := by
  let a := A K f
  let endOfOpening := a.firstRounds n+3
  have room : endOfOpening ≤ a.copies.span n := by
    change a.firstRounds n+3 ≤ a.firstRounds n+3+a.secondRounds n+1
    omega
  have clipped : a.copies.readCopy n (t.take (start K f n i)) i =
      (a.copies.readCopy n t i).take endOfOpening := by
    change ((t.take (off K f n i + endOfOpening)).drop (off K f n i)).take (a.copies.span n) =
      ((t.drop (off K f n i)).take (a.copies.span n)).take endOfOpening
    simp only [List.drop_take, Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left room, Nat.min_eq_right room]
  unfold recorded
  rw [clipped]
  exact OwfCommit.NativeRecordingTree.recordedFirst_take
    (a.setup n) (selected K f n i) (a.copies.readCopy n t i)

theorem acknowledged_atCut (t : Transcript) :
    acknowledged K f n i (t.take (start K f n i)) = acknowledged K f n i t :=
  congrArg Option.isSome (recorded_atCut K f n i t)

theorem words_length (r : Tape (A K f) n) : (words K f n normal i r).length = (A K f).secondRounds n := by
  have rounds := (ExchangeGrammar.grammarAt K f n (fit K f n normal) ((A K f).copies.pair n i).1
    ((A K f).copies.pair n i).2).1.2
  exact (ParentJobCoins.replies_length _ _).trans rounds

private theorem copyReply_at {H input a b s r : _} (T : TreeCode H input a b s r)
    (S : CopySetup H input) (coins : Bits (S.receiverCoins r)) (t : Transcript) (m : Message)
    (k : ℕ) (index : t.length = a+3+k) (inside : k < b) :
    S.replyWire T coins t m = ((S.recordedFirst T t).map fun (_,first) =>
      T.secondReply (S.receiverTreeTape coins) first (CopySetup.secondPart (r₁ := a) (r₂ := b) t) m).getD [] := by
  have notFirst : ¬ t.length < a := by omega
  have slot : t.length-a = k+3 := by omega
  simp [CopySetup.replyWire, notFirst, slot, inside]

/-- At a second-phase job clock, the original guarded receiver emits the
word at that position of this fixed tape. A rejected opening or sender word
has the original blank reply. -/
theorem reply_word (R : PublicStop.Rule) (r : Tape (A K f) n) (t : Transcript) (m : Message)
    (late : start K f n i ≤ t.length) (early : t.length < start K f n i + (A K f).secondRounds n) :
    wire (A K f) n R r t m =
      if (R.valid n t && R.senderOK n t m) && acknowledged K f n i t then
        (words K f n normal i r)[t.length-start K f n i]?.getD [] else [] := by
  let P := A K f
  let offset := off K f n i
  let pre := t.take offset
  let localTrace := t.drop offset
  let k := t.length - start K f n i
  have begin : start K f n i = offset + P.firstRounds n + 3 := rfl
  change t.length < start K f n i + P.secondRounds n at early
  have inside : k < P.secondRounds n := by dsimp [k]; omega
  have pastCopy : offset ≤ t.length := by omega
  have preLen : pre.length = offset := by rw [List.length_take, Nat.min_eq_left pastCopy]
  have traceLen : localTrace.length = t.length-offset := List.length_drop ..
  have room : localTrace.length < P.copies.span n := by
    change localTrace.length < P.firstRounds n + 3 + P.secondRounds n + 1
    omega
  have readCopy : P.copies.readCopy n t i = localTrace := by
    change localTrace.take (P.copies.span n) = localTrace
    exact List.take_of_length_le room.le
  have split : pre ++ localTrace = t := List.take_append_drop ..
  have copy : P.copies.protocol.reply n r t m =
      (P.copies.selectedCode n i).reply (P.copies.receiverTape n r i) localTrace m := by
    rw [← split, P.copies.reply_at_copy n normal _ i pre localTrace preLen room m]
  change (R.protocol P.copies.protocol).reply n r t m = _
  simp only [PublicStop.Rule.protocol, copy]
  by_cases permitted : (R.valid n t && R.senderOK n t m) = true
  · simp only [permitted, Bool.true_and, ite_true]
    let S := P.setup n
    let T := selected K f n i
    let tape := P.copies.receiverTape n r i
    change S.replyWire T tape localTrace m = _
    have position : localTrace.length = P.firstRounds n + 3 + k := by dsimp [k]; omega
    have localIndex : (CopySetup.secondPart (r₁ := P.firstRounds n) (r₂ := P.secondRounds n) localTrace).length = k := by
      unfold CopySetup.secondPart
      rw [List.length_take, List.length_drop]
      have gone : localTrace.length - (P.firstRounds n+3) = k := by dsimp [k]; omega
      rw [gone, Nat.min_eq_right inside.le]
    unfold acknowledged
    rw [readCopy]
    change S.replyWire T tape localTrace m =
      if (S.recordedFirst T localTrace).isSome then (words K f n normal i r)[k]?.getD [] else []
    rw [copyReply_at T S tape localTrace m k position inside]
    cases checked : S.recordedFirst T localTrace with
    | none => rfl
    | some result =>
      obtain ⟨σ, first⟩ := result
      simp only [Option.map_some, Option.getD_some, Option.isSome_some, ite_true]
      simpa only [fixedReply, words, rowTable, localIndex] using
        selected_fixedSecond K f n normal i (receiver_fits K f n normal i)
          (S.receiverTreeTape tape) first (CopySetup.secondPart (r₁ := P.firstRounds n) (r₂ := P.secondRounds n) localTrace) m
  · have no : (R.valid n t && R.senderOK n t m) = false := Bool.eq_false_iff.mpr permitted
    simp [no]

theorem reply_word_acked (R : PublicStop.Rule) (r : Tape (A K f) n) (t : Transcript) (m : Message)
    (late : start K f n i ≤ t.length) (early : t.length < start K f n i + (A K f).secondRounds n)
    (opened : acknowledged K f n i t = true) :
    wire (A K f) n R r t m =
      if R.valid n t && R.senderOK n t m then
        (words K f n normal i r)[t.length-start K f n i]?.getD [] else [] := by
  rw [reply_word K f n normal i R r t m late early, opened, Bool.and_true]

/-- Read a fixed slot in the flattened second schedule using its own job's
triangular row and acknowledgment list. -/
theorem words_at_job (r : Tape (A K f) n) (prior later : Jobs) (id : ℕ) (N : NodeSpec)
    (partition : secondOrder (shape K f n normal i) = prior ++ (id,N)::later)
    (slot : ℕ) (inside : slot < N.rounds) :
    (words K f n normal i r)[clock prior + slot]?.getD [] =
      (rowReplies 0 (rowTable K f n normal i r id N))[slot]?.getD [] := by
  let rows := rowTable K f n normal i r
  change (repliesTo rows (secondOrder (shape K f n normal i)))[clock prior+slot]?.getD [] = _
  have split : repliesTo rows (secondOrder (shape K f n normal i)) =
      repliesTo rows prior ++ (rowReplies 0 (rows id N) ++ repliesTo rows later) :=
    (congrArg (repliesTo rows) partition).trans (by simp [repliesTo])
  rw [split, ← ParentJobCoins.replies_length rows prior]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left]
  simpa only [ParentJobCoins.row_length, NodeSpec.rounds] using inside

theorem reply_at_job (R : PublicStop.Rule) (r : Tape (A K f) n) (t : Transcript) (m : Message)
    (prior later : Jobs) (id : ℕ) (N : NodeSpec)
    (partition : secondOrder (shape K f n normal i) = prior ++ (id,N)::later)
    (slot : ℕ) (inside : slot < N.rounds)
    (atClock : t.length = SecondJobGuard.start K f n i prior + slot) :
    wire (A K f) n R r t m =
      if (R.valid n t && R.senderOK n t m) && acknowledged K f n i t then
        (rowReplies 0 (rowTable K f n normal i r id N))[slot]?.getD [] else [] := by
  have total : (A K f).secondRounds n = clock prior + N.rounds + clock later := by
    have rounds := (ExchangeGrammar.grammarAt K f n (fit K f n normal) ((A K f).copies.pair n i).1
      ((A K f).copies.pair n i).2).1.2
    change clock (secondOrder (shape K f n normal i)) = (A K f).secondRounds n at rounds
    rw [← rounds, partition]
    simp [clock, Nat.add_assoc]
  have position : t.length = start K f n i + clock prior + slot := atClock
  have late : start K f n i ≤ t.length := by omega
  have early : t.length < start K f n i + (A K f).secondRounds n := by omega
  have index : t.length - start K f n i = clock prior + slot := by omega
  rw [reply_word K f n normal i R r t m late early, index,
    words_at_job K f n normal i r prior later id N partition slot inside]

end
end OwfCommit.SecondJobReplies
