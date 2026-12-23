import V19FallbackLaw
import V19SelectedFallback

/-! Factor the actual second checkpoint through the parsed coins other than its fallback. -/
namespace OwfCommit.V19FallbackCheckpoint

open NativeHonestTree NativePhaseHiding InteractiveHashing ClassicalInteraction HonestOpening SharedHiding
open TwoPhaseCommitment TwoPhaseReplay V19Parameters

noncomputable section

/-- A checked opening admits a second native readout, which may need its fallback. -/
def completedIndex {width : ℕ} (H : HonestOpening.Primitives) (t : TwoPhaseTape)
    (opened : FirstTree) (p : Transcript) : Option (Bits width) :=
  if opened.verify H && t.imagesMatch H.image opened then
    let tree := t.secondTree
    (tree.completedRoot tree.postorder p).bind (fun r => decodeBits width r.index)
  else none

theorem secondValue_eq {width : ℕ} (H : HonestOpening.Primitives) (t : TwoPhaseTape)
    (opened : FirstTree) (p : Transcript) (fallback : Bits width) :
    V19SelectedFallback.secondValue H t opened p fallback =
      (completedIndex H t opened p).getD fallback := by
  unfold V19SelectedFallback.secondValue completedIndex
  split_ifs <;> rfl

/-- `completed` distinguishes a missing first opening from an opening whose
second output uses the private fallback. -/
structure Observation (input : ℕ) where
  openingPrefix : Transcript
  transcript : Transcript
  weight : ℝ
  completed : Option (Option (Bits (input+1)))

def Observation.checkpoint {input : ℕ} (o : Observation input) (fallback : Bits (input+1)) : Checkpoint input :=
  ⟨o.transcript,o.completed.map (·.getD fallback),o.weight⟩

section Selected

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev sched := V19Grid.schedule K f
private abbrev S := (sched K f).setup n
private abbrev T := V19RootReplay.selectedCode K f h A
private abbrev N := (sched K f).inputPred n
private abbrev Sender := Bits ((S K f (n := n)).senderCoins ((sched K f).treeSender n))
private abbrev Path (messages : Finset Message) :=
  SecondPath messages ((sched K f).firstRounds n) ((sched K f).secondRounds n)
private abbrev prim := NativeTreeProtocol.primitives (image (f n)) (K.target n) V19Mask.bitHash

/-- Evaluate the complete public checkpoint and the optional native output from
all the parsed coins except the independent second fallback. -/
def observe {messages : Finset Message} (Q : ReplyPolicy messages) (path : Path K f (n := n) messages)
    (other : V19FallbackLaw.Other K f (n := n)) : Observation (N K f (n := n)) :=
  let σ := other.1
  let tape := other.2.2.1
  let pad₁ := other.2.2.2
  let H := prim K f (n := n)
  let firstJobs := (tape.firstTree H.image).firstOrder
  let first := weightedPrefix Q (send firstJobs) ((sched K f).firstRounds n) [] path.1
  let key := path.2.1.1
  let br := path.2.1.2.1
  let ack := path.2.1.2.2
  let masked := List.ofFn (maskString (V19SelectedFallback.firstValue H tape first.1 pad₁) σ)
  let p₁ := first.1 ++ [(masked,key.val)]
  let hash := hashWire (S K f) σ key.val
  let p₂ := p₁ ++ [(hash,br.val)]
  let word := (((completion firstJobs first.1).bind (tape.firstOpening H.image)).map TreeOpeningCodec.firstEncode).getD []
  let opening := List.ofFn σ ++ word
  let p := p₂ ++ [(opening,ack.val)]
  let recorded := (S K f).recordedFirst (T K f h A) p
  let sends := fun q => recorded.elim [] (fun (_, open₁) =>
    (tape.secondChecked H ((T K f h A).firstProof open₁) q).message)
  let second := weightedPrefix (shiftPolicy Q p) sends ((sched K f).secondRounds n) [] path.2.2
  let complete := recorded.map (fun (_, open₁) => completedIndex H tape ((T K f h A).firstProof open₁) second.1)
  let weight := if choice (S K f (n := n)) key.val br.val = some true then
    first.2 * (Q.transition first.1 masked (some key) *
      (Q.transition p₁ hash (some br) * (Q.transition p₂ opening (some ack) * second.2))) else 0
  ⟨p, p ++ second.1, weight, complete⟩

theorem noRecordedOpening {messages : Finset Message} (Q : ReplyPolicy messages) (path : Path K f (n := n) messages)
    (other : V19FallbackLaw.Other K f (n := n)) :
    let o := observe K f h A Q path other
    o.completed = none ↔ (S K f).recordedFirst (T K f h A) o.openingPrefix = none := by
  simp only [observe, Option.map_eq_none_iff]

private theorem send_eq (s : Sender K f (n := n)) (p : Transcript) :
    NativePhaseHiding.secondSend (S K f) (T K f h A) p s = fun q =>
      ((S K f).recordedFirst (T K f h A) p).elim [] (fun (_, opened) =>
        ((V19MembershipTape.nativeTape K f h A s).secondChecked (prim K f (n := n))
          ((T K f h A).firstProof opened) q).message) := by
  funext q
  unfold NativePhaseHiding.secondSend
  cases (S K f).recordedFirst (T K f h A) p with
  | none => rfl
  | some v => exact V19SelectedFallback.selected_secondSend K f h A s v.2 q

private theorem index_eq (s : Sender K f (n := n)) (p q : Transcript) :
    NativePhaseHiding.secondIndex (S K f) (T K f h A) p s q =
      (((S K f).recordedFirst (T K f h A) p).map (fun (_, opened) =>
        completedIndex (prim K f (n := n)) (V19MembershipTape.nativeTape K f h A s)
          ((T K f h A).firstProof opened) q)).map (·.getD (V19SelectedFallback.fallbacks K f h A s).2) := by
  unfold NativePhaseHiding.secondIndex
  cases (S K f).recordedFirst (T K f h A) p with
  | none => rfl
  | some v =>
    obtain ⟨σ, opened⟩ := v
    exact congrArg some ((V19SelectedFallback.selected_secondPrivate K f h A s opened q).trans
      (secondValue_eq _ _ _ _ _))

set_option maxHeartbeats 800000 in
/-- The original checkpoint is recovered by substituting just the omitted second
fallback into the operational observation of all the other coins. -/
theorem checkpoint_eq {messages : Finset Message} (Q : ReplyPolicy messages) (path : Path K f (n := n) messages)
    (s : Sender K f (n := n)) :
    let parsed := V19FallbackLaw.split K f h A true s
    checkpoint (S K f) (T K f h A) Q s path = (observe K f h A Q path parsed.1).checkpoint parsed.2 := by
  have first := funext (V19SelectedOpening.selected_firstSend K f h A s)
  simp only [checkpoint, observe, Observation.checkpoint, V19FallbackLaw.split, ite_true,
    first, V19SelectedOpening.selected_firstOpen K f h A s,
    maskWire, V19SelectedFallback.selected_firstPrivate K f h A s, send_eq K f h A s,
    index_eq K f h A s, V19SelectedFallback.fallbacks, V19MembershipTape.nativeTape]
  rfl

/-- The actual index is absent exactly when the first opening was not recorded. -/
theorem index_none_iff {messages : Finset Message} (Q : ReplyPolicy messages) (path : Path K f (n := n) messages)
    (s : Sender K f (n := n)) :
    let o := observe K f h A Q path (V19FallbackLaw.split K f h A true s).1
    (checkpoint (S K f) (T K f h A) Q s path).index = none ↔
      (S K f).recordedFirst (T K f h A) o.openingPrefix = none := by
  dsimp only
  rw [checkpoint_eq K f h A Q path s]
  simp only [Observation.checkpoint, Option.map_eq_none_iff, noRecordedOpening K f h A Q path]

/-- The measured first checkpoint is the prefix used by the second observation. -/
theorem firstCheckpoint_eq_prefix {messages : Finset Message} (Q : ReplyPolicy messages)
    (path : Path K f (n := n) messages) (s : Sender K f (n := n)) :
    (V19PrefixHiding.firstCheckpoint Q (S K f) (T K f h A) (s,path.1,path.2.1)).1 =
      (observe K f h A Q path (V19FallbackLaw.split K f h A true s).1).openingPrefix := by
  have first := funext (V19SelectedOpening.selected_firstSend K f h A s)
  simp only [V19PrefixHiding.firstCheckpoint, observe, V19FallbackLaw.split, ite_true, first,
    V19SelectedOpening.selected_firstOpen K f h A s, maskWire,
    V19SelectedFallback.selected_firstPrivate K f h A s, V19SelectedFallback.fallbacks,
    V19MembershipTape.nativeTape]
  rfl

end Selected

end
end OwfCommit.V19FallbackCheckpoint
