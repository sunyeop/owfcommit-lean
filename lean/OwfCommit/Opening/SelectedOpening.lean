import OwfCommit.Opening.OpeningMembership

/-! Identify the opening of the selected scheduled code with its native tape. -/
namespace OwfCommit.SelectedOpening

open NativeHonestTree NativeTape.Reader HonestOpening TwoPhaseCommitment ClassicalInteraction
open ThresholdParameters ProtocolGrid RootReplay
open OpeningMembership PrefixHiding TwoPhaseReplay
noncomputable section

private theorem clock_action {H input a b a' b' s r : _}
    (action : ∀ {a b : ℕ}, TreeCode H input a b s r → Bits s → Transcript → Message)
    (ha : a = a') (hb : b = b') (T : TreeCode H input a b s r) :
    action (ha ▸ hb ▸ T : TreeCode H input a' b' s r) = action T := by
  cases ha
  cases hb
  rfl

private theorem clock_firstDecode {H input a b a' b' s r : _}
    (ha : a = a') (hb : b = b') (T : TreeCode H input a b s r) (w : Message) :
    let U : TreeCode H input a' b' s r := ha ▸ hb ▸ T
    (U.firstDecode w).map U.firstProof = (T.firstDecode w).map T.firstProof := by
  cases ha
  cases hb
  rfl

private abbrev gridProgram {n d pred : ℕ} (h : output n 0 < n) (θ : Grid n (pred+1)) :=
  program (pad (m := n) (ThresholdParameters.inputWidth n d)) (tree d θ h (Nat.zero_lt_succ _)) pred

private theorem normal_firstOpen {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1))
    (s : Bits (senderMax d pred h)) (p : Transcript) :
    (normalCode f h target mask θ).firstOpen s p =
      (gridProgram (d := d) h θ).firstOpen (NativeTreeProtocol.primitives (image f) target mask)
        Codecs.canonical (prefixBits (senderWidth_le d pred h θ) s) p := by
  unfold normalCode
  erw [clock_action (fun T => T.firstOpen)]
  rfl

private theorem normal_firstSend {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1))
    (s : Bits (senderMax d pred h)) (p : Transcript) :
    (normalCode f h target mask θ).firstSend s p =
      send ((gridProgram (d := d) h θ).firstJobs (NativeTreeProtocol.primitives (image f) target mask)
        (prefixBits (senderWidth_le d pred h θ) s)) p := by
  unfold normalCode
  erw [clock_action (fun T => T.firstSend)]
  rfl

private theorem normal_firstDecode {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1))
    (w : Message) :
    ((normalCode f h target mask θ).firstDecode w).map (normalCode f h target mask θ).firstProof =
      TreeOpeningCodec.firstDecode w := by
  unfold normalCode
  erw [clock_firstDecode]
  change (TreeOpeningCodec.firstDecode w).map id = _
  exact congrFun Option.map_id _

section Selected

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))

/-- The stored first proof of the chosen scheduled code uses the canonical decoder. -/
theorem selected_firstDecode (w : Message) :
    ((selectedCode K f h A).firstDecode w).map (selectedCode K f h A).firstProof =
      TreeOpeningCodec.firstDecode w := by
  let P : Grid n (rootPred F n+1) → ∀ {H input r₁ r₂ sender receiver},
      TreeCode H input r₁ r₂ sender receiver → Prop :=
    fun _ _ _ _ _ _ _ T => (T.firstDecode w).map T.firstProof = TreeOpeningCodec.firstDecode w
  exact threshold_induction K f n h (ScheduledSecurity.selectedIndex K f h A) 0 P
    (fun θ => normal_firstDecode (f n) h (K.target n) ToeplitzMask.bitHash θ w)

private theorem scheduled_actions (s : Bits ((schedule K f).treeSender n)) (p : Transcript)
    (fit : senderWidthAt (d n) (rootPred F n) h (selected A (rootPred F n+1)) ≤ (schedule K f).treeSender n) :
    let P := gridProgram (d := d n) h (selected A (rootPred F n+1))
    let H := NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash
    let t := prefixBits fit s
    (selectedCode K f h A).firstOpen s p = P.firstOpen H Codecs.canonical t p ∧
    (selectedCode K f h A).firstSend s p = send (P.firstJobs H t) p := by
  let P : Grid n (rootPred F n+1) → ∀ {H input r₁ r₂ sender receiver},
      TreeCode H input r₁ r₂ sender receiver → Prop :=
    fun θ _ _ _ _ sender _ T => ∀ fit : senderWidthAt (d n) (rootPred F n) h θ ≤ sender,
      ∀ t : Bits sender,
        let C := gridProgram (d := d n) h θ
        let H := NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash
        T.firstOpen t p = C.firstOpen H Codecs.canonical (prefixBits fit t) p ∧
        T.firstSend t p = send (C.firstJobs H (prefixBits fit t)) p
  have native := threshold_induction K f n h (ScheduledSecurity.selectedIndex K f h A) 0 P (fun θ => by
    intro fit t
    exact ⟨normal_firstOpen (f n) h (K.target n) ToeplitzMask.bitHash θ t p,
      normal_firstSend (f n) h (K.target n) ToeplitzMask.bitHash θ t p⟩)
  rw [threshold_selected K f h A] at native
  exact native fit s

private abbrev fits (pred : ℕ) : Prop :=
  senderWidthAt (d n) pred h (selected A (pred+1)) ≤ (schedule K f).treeSender n

private theorem selectedFits : fits K f h A ((schedule K f).inputPred n) := by
  rw [fits, senderMax_eq K f n h]
  apply senderWidth_le

private theorem nativeFits : fits K f h A (rootPred F n) := by
  rw [← inputPred_eq K f n]
  exact selectedFits K f h A

private def readAt (pred : ℕ) (t : Bits ((schedule K f).treeSender n)) : Option TwoPhaseTape :=
  if fit : fits K f h A pred then
    some ((gridProgram (d := d n) h (selected A (pred+1))).tape (prefixBits fit t))
  else none

private abbrev S := (schedule K f).setup n
private abbrev T := selectedCode K f h A

private theorem nativeTape_read (s : Bits ((S K f (n := n)).senderCoins ((schedule K f).treeSender n))) :
    let t := (S K f (n := n)).senderTreeTape s
    let P := gridProgram (d := d n) h (selected A (rootPred F n+1))
    MembershipTape.nativeTape K f h A s = P.tape (prefixBits (nativeFits K f h A) t) := by
  let t := (S K f (n := n)).senderTreeTape s
  have recorded : readAt K f h A ((schedule K f).inputPred n) t = some (MembershipTape.nativeTape K f h A s) := by
    rw [readAt, dite_eq_left (selectedFits K f h A)]
    rfl
  rw [inputPred_eq K f n, readAt, dite_eq_left (nativeFits K f h A), Option.some.injEq] at recorded
  exact recorded.symm

/-- The selected sender's first action runs the native chronological jobs at every wire prefix. -/
theorem selected_firstSend (s : Bits ((S K f (n := n)).senderCoins ((schedule K f).treeSender n)))
    (p : Transcript) :
    (T K f h A).firstSend ((S K f).senderTreeTape s) p =
      send ((MembershipTape.nativeTape K f h A s).firstTree (image (f n))).firstOrder p := by
  rw [nativeTape_read K f h A s]
  exact (scheduled_actions K f h A ((S K f).senderTreeTape s) p (nativeFits K f h A)).2

/-- Encode the opening of the selected native tape on the given first prefix. -/
theorem selected_firstOpen (s : Bits ((S K f (n := n)).senderCoins ((schedule K f).treeSender n)))
    (p : Transcript) :
    let tape := MembershipTape.nativeTape K f h A s
    let im := image (f n)
    (T K f h A).firstOpen ((S K f).senderTreeTape s) p =
      (((completion (tape.firstTree im).firstOrder p).bind (tape.firstOpening im)).map TreeOpeningCodec.firstEncode).getD [] := by
  dsimp only
  rw [nativeTape_read K f h A s]
  exact (scheduled_actions K f h A ((S K f).senderTreeTape s) p (nativeFits K f h A)).1

/-- The canonical first opening reveals exactly the images of the selected scheduled tape. -/
theorem selected_firstOpen_imagesMatch (s : Bits ((S K f (n := n)).senderCoins ((schedule K f).treeSender n)))
    (p : Transcript) {Fopen : FirstTree}
    (decoded : TreeOpeningCodec.firstDecode ((T K f h A).firstOpen ((S K f).senderTreeTape s) p) = some Fopen) :
    (MembershipTape.nativeTape K f h A s).imagesMatch (image (f n)) Fopen = true := by
  let t := (S K f (n := n)).senderTreeTape s
  let pred := rootPred F n
  let P := gridProgram (d := d n) h (selected A (pred+1))
  let fit := nativeFits K f h A
  rw [(scheduled_actions K f h A t p fit).1] at decoded
  rw [nativeTape_read K f h A s]
  exact programFirstOpen_imagesMatch P (NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash)
    (prefixBits fit t) p decoded

/-- Read phase-two membership from the recorded first opening alone. -/
def membership (p : Transcript) : Fin ((schedule K f).inputPred n+1) → Bool :=
  match (S K f (n := n)).recordedFirst (T K f h A) p with
  | none => fun _ => false
  | some (_, opened) => rootPattern A true _ ((T K f h A).firstProof opened)

/-- Every positive first checkpoint has the same membership pattern in the
public opening as on the original private sender tape. -/
theorem recognize {messages : Finset Message} (Q : ReplyPolicy messages)
    (a : Raw (S K f (n := n)) (messages := messages) (r₁ := (schedule K f).firstRounds n)
      (sender := (schedule K f).treeSender n))
    (ha : 0 < (firstCheckpoint Q (S K f) (T K f h A) a).2) :
    membership K f h A (firstCheckpoint Q (S K f) (T K f h A) a).1 =
      MembershipTape.pattern K f h A true a.1 := by
  let prior := (weightedPrefix Q ((T K f h A).firstSend ((S K f).senderTreeTape a.1))
      ((schedule K f).firstRounds n) [] a.2.1).1
  obtain ⟨σ, opened, recorded, decoded⟩ := checkpoint_decoded Q (S K f) (T K f h A) a ha
  have canonical : TreeOpeningCodec.firstDecode ((T K f h A).firstOpen ((S K f).senderTreeTape a.1) prior) =
      some ((T K f h A).firstProof opened) := by
    rw [← selected_firstDecode K f h A]
    change (Option.map (T K f h A).firstProof
      ((T K f h A).firstDecode ((T K f h A).firstOpen ((S K f).senderTreeTape a.1) prior))) = _
    rw [decoded]
    rfl
  rw [membership, recorded]
  exact nativeTape_recognizes K f h A true a.1 (selected_firstOpen_imagesMatch K f h A a.1 prior canonical)

end Selected

end
end OwfCommit.SelectedOpening
