import OwfCommit.Opening.SelectedOpening

/-!
Private outputs and public messages of the selected tree encoding.
-/
namespace OwfCommit.SelectedFallback

open NativeHonestTree HonestOpening ClassicalInteraction InteractiveHashing TwoPhaseCommitment
open ThresholdParameters ProtocolGrid RootReplay

noncomputable section

/-- Decode the first root record when the native run completes. -/
def firstValue {width : ℕ} (H : Primitives) (t : TwoPhaseTape) (p : Transcript) (fallback : Bits width) : Bits width :=
  let tree := t.firstTree H.image
  ((tree.completedRoot tree.firstOrder p).bind (fun r => decodeBits width r.index)).getD fallback

/-- The second root record is used only after the native first-opening checks. -/
def secondValue {width : ℕ} (H : Primitives) (t : TwoPhaseTape) (first : FirstTree)
    (p : Transcript) (fallback : Bits width) : Bits width :=
  if first.verify H && t.imagesMatch H.image first then
    let tree := t.secondTree
    ((tree.completedRoot tree.postorder p).bind (fun r => decodeBits width r.index)).getD fallback
  else fallback

private abbrev Coins (pred : ℕ) := TwoPhaseTape × Bits (pred+1) × Bits (pred+1)

private def Readout {H input a b s r pred : _} (T : TreeCode H input a b s r)
    (native : Primitives) (read : Bits s → Coins pred) : Prop :=
  ∀ t p,
    HEq (T.firstPrivate t p) (firstValue native (read t).1 p (read t).2.1) ∧
    ∀ opened : T.First,
      T.secondSend t opened p = ((read t).1.secondChecked native (T.firstProof opened) p).message ∧
      HEq (T.secondPrivate t opened p) (secondValue native (read t).1 (T.firstProof opened) p (read t).2.2)

private theorem readout_clock {H input a b a' b' s r pred : _}
    (ha : a = a') (hb : b = b') (T : TreeCode H input a b s r)
    (native : Primitives) (read : Bits s → Coins pred) :
    Readout (ha ▸ hb ▸ T : TreeCode H input a' b' s r) native read ↔ Readout T native read := by
  cases ha
  cases hb
  rfl

private abbrev reader {n pred : ℕ} (d : ℕ) (h : output n 0 < n) (θ : Grid n (pred+1)) :=
  NativeTape.Reader.sender (pad (m := n) (ThresholdParameters.inputWidth n d)) (tree d θ h (Nat.zero_lt_succ _)) (pred+1)

private theorem normal_readout {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    Readout (normalCode f h target mask θ) (NativeTreeProtocol.primitives (image f) target mask)
      (fun t => (reader d h θ).read (prefixBits (senderWidth_le d pred h θ) t)) := by
  unfold normalCode
  erw [readout_clock]
  intro t p
  refine ⟨HEq.rfl,?_⟩
  intro opened
  exact ⟨rfl,HEq.rfl⟩

section Selected

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev setup := (schedule K f).setup n
private abbrev senderWidth := (schedule K f).treeSender n
private abbrev senderTape := Bits ((setup K f (n := n)).senderCoins (senderWidth K f (n := n)))
private abbrev code := selectedCode K f h A
private abbrev pred := (schedule K f).inputPred n
private abbrev prim := NativeTreeProtocol.primitives (image (f n)) (K.target n) ToeplitzMask.bitHash

private abbrev fits (p : ℕ) : Prop :=
  senderWidthAt (d n) p h (selected A (p+1)) ≤ senderWidth K f (n := n)

private theorem fit : fits K f h A (pred K f (n := n)) := by
  rw [fits, senderWidth, senderMax_eq K f n h]
  exact senderWidth_le (d n) _ h _

private def readAt (p : ℕ) (le : fits K f h A p) (s : Bits (senderWidth K f (n := n))) : Coins p :=
  (reader (d n) h (selected A (p+1))).read (prefixBits le s)

private theorem scheduled_readout (le : fits K f h A (rootPred F n)) :
    Readout (code K f h A) (prim K f (n := n)) (readAt K f h A (rootPred F n) le) := by
  let P : Grid n (rootPred F n+1) → ∀ {H input r₁ r₂ s r}, TreeCode H input r₁ r₂ s r → Prop :=
    fun θ _ _ _ _ s _ T => ∀ fit : senderWidthAt (d n) (rootPred F n) h θ ≤ s,
      Readout T (prim K f (n := n)) (fun t => (reader (d n) h θ).read (prefixBits fit t))
  have native := threshold_induction K f n h (ScheduledSecurity.selectedIndex K f h A) 0 P (fun θ fit =>
    normal_readout (f n) h (K.target n) ToeplitzMask.bitHash θ)
  rw [threshold_selected K f h A] at native
  exact native le

private theorem transport {p q : ℕ} (eq : p = q) (u : fits K f h A p) (v : fits K f h A q)
    (native : Readout (code K f h A) (prim K f (n := n)) (readAt K f h A p u)) :
    Readout (code K f h A) (prim K f (n := n)) (readAt K f h A q v) := by
  cases eq
  exact native

private theorem actual_readout :
    Readout (code K f h A) (prim K f (n := n)) (readAt K f h A (pred K f (n := n)) (fit K f h A)) := by
  have eq := inputPred_eq K f n
  have le := fit K f h A
  change fits K f h A ((schedule K f).inputPred n) at le
  rw [eq] at le
  exact transport K f h A eq.symm le (fit K f h A) (scheduled_readout K f h A le)

/-- The two private uniform fallback strings read at the selected grid component. -/
def fallbacks (s : senderTape K f (n := n)) : Bits (pred K f (n := n)+1) × Bits (pred K f (n := n)+1) :=
  (MembershipTape.nativeCoins K f h A s).2

/-- Exact first private readout, including every incomplete or malformed transcript. -/
theorem selected_firstPrivate (s : senderTape K f (n := n)) (p : Transcript) :
    (code K f h A).firstPrivate ((setup K f).senderTreeTape s) p =
      firstValue (prim K f (n := n)) (MembershipTape.nativeTape K f h A s) p (fallbacks K f h A s).1 :=
  eq_of_heq (actual_readout K f h A ((setup K f).senderTreeTape s) p).1

/-- Exact second private readout for every stored first opening and transcript. -/
theorem selected_secondPrivate (s : senderTape K f (n := n)) (opened : (code K f h A).First) (p : Transcript) :
    (code K f h A).secondPrivate ((setup K f).senderTreeTape s) opened p =
      secondValue (prim K f (n := n)) (MembershipTape.nativeTape K f h A s)
        ((code K f h A).firstProof opened) p (fallbacks K f h A s).2 :=
  eq_of_heq ((actual_readout K f h A ((setup K f).senderTreeTape s) p).2 opened).2

/-- Second-phase public tree sends are functions of the native tape and first opening. -/
theorem selected_secondSend (s : senderTape K f (n := n)) (opened : (code K f h A).First) (p : Transcript) :
    (code K f h A).secondSend ((setup K f).senderTreeTape s) opened p =
      ((MembershipTape.nativeTape K f h A s).secondChecked
        (prim K f (n := n)) ((code K f h A).firstProof opened) p).message :=
  ((actual_readout K f h A ((setup K f).senderTreeTape s) p).2 opened).1

/-- Changing the fallback strings while keeping the native tape fixed preserves every tree send. -/
theorem treeSends_agree (s t : senderTape K f (n := n)) (p : Transcript)
    (same : MembershipTape.nativeTape K f h A s = MembershipTape.nativeTape K f h A t) :
    (code K f h A).firstSend ((setup K f).senderTreeTape s) p =
      (code K f h A).firstSend ((setup K f).senderTreeTape t) p ∧
    ∀ opened : (code K f h A).First,
      (code K f h A).secondSend ((setup K f).senderTreeTape s) opened p =
        (code K f h A).secondSend ((setup K f).senderTreeTape t) opened p := by
  refine ⟨?_, fun opened => ?_⟩
  · rw [SelectedOpening.selected_firstSend K f h A s, SelectedOpening.selected_firstSend K f h A t, same]
  · rw [selected_secondSend K f h A s, selected_secondSend K f h A t, same]

end Selected

end
end OwfCommit.SelectedFallback
