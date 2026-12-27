import OwfCommit.Commitment.TwoPhaseCommitment
import OwfCommit.Commitment.SharedHiding
import OwfCommit.Binding.PacketExpectation

/-!
# Adaptive replay of one compiled two-phase copy

The scalar replay records all receiver aborts. Its three public exchanges
between the tree phases compute the exact messages sent by the copy code,
including the responses to invalid keys, branch messages and acknowledgments.
-/

namespace OwfCommit.TwoPhaseReplay

open ClassicalInteraction HonestOpening SharedHiding TwoPhaseCommitment
open scoped ENNReal
noncomputable section

variable {H input r₁ r₂ sender receiver} (S : CopySetup H input)
  (T : TreeCode H input r₁ r₂ sender receiver)

/-- The one-copy bit protocol whose sender is exactly the two-phase copy code. -/
def protocol : BitProtocol where
  rounds _ := CopySetup.rounds (r₁ := r₁) (r₂ := r₂)
  senderCoins _ := S.senderCoins sender
  receiverCoins _ := S.receiverCoins receiver
  send _ := (S.copyCode T).send
  reply _ := (S.copyCode T).reply
  openBit _ := (S.copyCode T).reveal
  verify _ t b w := ((S.copyCode T).decode t w).any fun c => c.bit == b && c.verify H

/-- The compile schedule uses the same one-copy wire sender and decoder. -/
theorem scheduled_protocol (A : Schedule) (n : ℕ) (i : Fin (A.componentsPred n+1))
    (j : Fin (A.repetitionsPred n+1)) :
    copyProtocol A.copies n ((A.copies.pair n).symm (i,j)) = protocol (A.setup n) (A.tree n i j) := by
  simp only [copyProtocol, SharedCommitment.Copies.selectedCode, Equiv.apply_symm_apply]
  rfl

private theorem drop_prefix (p t : Transcript) (k : ℕ) (hk : p.length = k) :
    (p++t).drop k = t := by
  rw [← hk, List.drop_append, Nat.sub_self]
  simp

/-- The first root value is masked before the receiver announces a key. -/
def maskWire (σ : Bits (input+1)) (tape : Bits sender) (p : Transcript) : Message :=
  List.ofFn (maskString (T.firstPrivate tape p) σ)

/-- A malformed key has the actual blank response. -/
def hashWire (σ : Bits (input+1)) (key : Message) : Message :=
  ((InteractiveHashing.decodeBits S.keyWidth key).map fun k => H.targetHash (List.ofFn k) (List.ofFn σ)).getD []

/-- Read the branch only after the receiver has seen the hash reply. -/
def choice (key br : Message) : Option Bool :=
  (InteractiveHashing.decodeBits S.keyWidth key).bind fun _ =>
    match br with
    | [b] => some b
    | _ => none

def choiceWire (σ : Bits (input+1)) (seed : Bits S.seedWidth) (tape : Bits sender)
    (b : Bool) (p : Transcript) (key br : Message) : Message :=
  match choice S key br with
  | none => []
  | some true => List.ofFn σ ++ T.firstOpen tape p
  | some false => List.ofFn seed ++ [b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ))]

private theorem send_first (b : Bool) (s : Bits (S.senderCoins sender)) (t : Transcript)
    (h : t.length < r₁) : S.sendWire T b s t = T.firstSend (S.senderTreeTape s) t := by
  simp only [CopySetup.sendWire, ite_eq_left h]

private theorem send_mask (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (h : p.length = r₁) : S.sendWire T b s p = maskWire T (S.sigma s) (S.senderTreeTape s) p := by
  simp only [CopySetup.sendWire, h, lt_self_iff_false, ite_false, Nat.sub_self]
  rw [CopySetup.firstPart, List.take_of_length_le h.le]
  rfl

private theorem send_hash (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (h : p.length = r₁) (key : Message) :
    S.sendWire T b s (p ++ [(maskWire T (S.sigma s) (S.senderTreeTape s) p,key)]) =
      hashWire S (S.sigma s) key := by
  simp [-List.ofFn_succ, CopySetup.sendWire, CopySetup.maskKey, drop_prefix _ _ _ h,
    List.length_append, h, maskWire, hashWire]
  cases InteractiveHashing.decodeBits S.keyWidth key <;> rfl

private theorem choice_header (σ : Bits (input+1)) (tape : Bits sender) (p tail : Transcript)
    (hp : p.length = r₁) (key br : Message) :
    S.parseHeader (r₁ := r₁)
      (p ++ ((maskWire T σ tape p,key) :: (hashWire S σ key,br) :: tail)) =
    (InteractiveHashing.decodeBits S.keyWidth key).bind (fun k =>
      (choice S key br).map fun branch =>
        ⟨maskString (T.firstPrivate tape p) σ, k, hashWire S σ key, branch⟩) := by
  rw [CopySetup.parseHeader, drop_prefix _ _ _ hp]
  cases hk : InteractiveHashing.decodeBits S.keyWidth key with
  | none =>
    rcases br with _ | ⟨b, _ | ⟨b', more⟩⟩ <;> simp [-List.ofFn_succ, hk, maskWire, choice]
  | some k =>
    rcases br with _ | ⟨b, _ | ⟨b', more⟩⟩ <;>
      simp [-List.ofFn_succ, hk, maskWire, choice, hashWire, S.hashWidth]

private theorem send_choice (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (hp : p.length = r₁) (key br : Message) :
    S.sendWire T b s
      (p ++ [(maskWire T (S.sigma s) (S.senderTreeTape s) p,key),(hashWire S (S.sigma s) key,br)]) =
      choiceWire S T (S.sigma s) (S.seed s) (S.senderTreeTape s) b p key br := by
  simp only [CopySetup.sendWire, List.length_append, hp, List.length_cons, List.length_nil,
    Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left]
  rw [choice_header S T (S.sigma s) (S.senderTreeTape s) p [] hp key br]
  have first : CopySetup.firstPart (r₁ := r₁)
      (p ++ [(maskWire T (S.sigma s) (S.senderTreeTape s) p,key),(hashWire S (S.sigma s) key,br)]) = p := by
    unfold CopySetup.firstPart
    rw [List.take_append_of_le_length hp.symm.le, List.take_of_length_le hp.le]
  rw [first]
  cases hk : InteractiveHashing.decodeBits S.keyWidth key with
  | none => simp [choiceWire, choice, hk]
  | some k =>
    cases h : choice S key br with
    | none => simp [choiceWire, h]
    | some c => cases c <;> simp [choiceWire, h]

private theorem recorded_append (p q : Transcript) (hp : p.length = r₁ + 3) :
    S.recordedFirst T (p++q) = S.recordedFirst T p := by
  have hdrop : (p++q).drop r₁ = p.drop r₁ ++ q := by
    rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
  have htake : CopySetup.firstPart (r₁ := r₁) (p++q) = CopySetup.firstPart (r₁ := r₁) p := by
    exact List.take_append_of_le_length (by omega)
  have len : (p.drop r₁).length = 3 := by rw [List.length_drop, hp, Nat.add_sub_cancel_left]
  cases h : p.drop r₁ with
  | nil => simp [h] at len
  | cons a tail =>
    cases tail with
    | nil => simp [h] at len
    | cons b tail =>
      cases tail with
      | nil => simp [h] at len
      | cons c tail =>
        cases tail with
        | nil =>
          obtain ⟨mask,key⟩ := a
          obtain ⟨hash,br⟩ := b
          obtain ⟨word,ack⟩ := c
          rcases br with _ | ⟨br, _ | ⟨br', bs⟩⟩ <;>
            rcases ack with _ | ⟨ack, _ | ⟨ack', ks⟩⟩ <;> (try cases ack) <;>
            simp [-List.ofFn_succ, CopySetup.recordedFirst, CopySetup.parseHeader, hdrop, h,
              CopySetup.checkedFirst, htake]
        | cons d tail => simp [h] at len

/-- The verified second tree sends its actual messages and final mask.
Any prefix with no verified first opening receives only blank padding. -/
def tailWire (record : Option (Bits (input+1) × T.First)) (tape : Bits sender)
    (b : Bool) (history : Transcript) : Message :=
  (record.map fun (_, first) =>
    if history.length < r₂ then T.secondSend tape first history
    else if history.length = r₂ then List.ofFn (maskBit (T.secondPrivate tape first history) b)
    else []).getD []

private theorem send_tail (b : Bool) (s : Bits (S.senderCoins sender)) (p t : Transcript)
    (hp : p.length = r₁ + 3) (ht : t.length < r₂+1) :
    S.sendWire T b s (p++t) =
      tailWire T (S.recordedFirst T p) (S.senderTreeTape s) b t := by
  have notFirst : ¬ (p++t).length < r₁ := by simp only [List.length_append, hp]; omega
  have time : (p++t).length - r₁ = t.length + 3 := by simp only [List.length_append, hp]; omega
  have elapsed : CopySetup.secondPart (r₁ := r₁) (r₂ := r₂) (p++t) = t := by
    rw [CopySetup.secondPart, drop_prefix _ _ _ hp]
    exact List.take_of_length_le (by omega)
  simp only [CopySetup.sendWire, ite_eq_right notFirst, time, recorded_append S T p t hp, elapsed, tailWire]

section Replay

variable {messages : Finset Message} (Q : ReplyPolicy messages) (test : Outcome → ℝ)

/-- One message exchange with the original abort mass and the last message retained. -/
def exchange (t : Transcript) (m : Message) (next : (↥messages) → ℝ) : ℝ :=
  ∑ o, Q.transition t m o * match o with
    | none => test (t,some m)
    | some r => next r

private theorem exchange_congr (t : Transcript) (m : Message) (f g : (↥messages) → ℝ)
    (h : ∀ r, f r = g r) : exchange Q test t m f = exchange Q test t m g := by
  unfold exchange
  apply Finset.sum_congr rfl
  rintro (_ | r) _
  · rfl
  · rw [show (match some r with | none => test (t, some m) | some x => f x) = f r from rfl, h]

private theorem exchange_sub (t : Transcript) (m : Message) (f g : (↥messages) → ℝ) :
    exchange Q test t m f - exchange Q test t m g =
      ∑ r : ↥messages, Q.transition t m (some r) * (f r - g r) := by
  simp only [exchange, Fintype.sum_option, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, ← mul_sub]

def tail (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript) : ℝ :=
  play (shiftPolicy Q p) (tailWire T (S.recordedFirst T p) (S.senderTreeTape s) b)
    (fun t m => test (p++t,some m)) (r₂+1) (fun t => test (p++t,none)) []

def afterFirst (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript) : ℝ :=
  let σ := S.sigma s
  let tape := S.senderTreeTape s
  let masked := maskWire T σ tape p
  exchange Q test p masked fun key =>
    let p₁ := p ++ [(masked,key.val)]
    let hash := hashWire S σ key.val
    exchange Q test p₁ hash fun br =>
      let p₂ := p₁ ++ [(hash,br.val)]
      let answer := choiceWire S T σ (S.seed s) tape b p key.val br.val
      exchange Q test p₂ answer fun ack =>
        tail S T Q test b s (p₂ ++ [(answer,ack.val)])

private theorem no_record (σ : Bits (input+1)) (tape : Bits sender) (p : Transcript)
    (hp : p.length = r₁) (key br a ack : Message) (notSecond : choice S key br ≠ some true) :
    S.recordedFirst T (p ++ [(maskWire T σ tape p,key),(hashWire S σ key,br),(a,ack)]) = none := by
  rw [CopySetup.recordedFirst, choice_header S T σ tape p [(a,ack)] hp key br]
  cases hk : InteractiveHashing.decodeBits S.keyWidth key with
  | none => rfl
  | some k =>
    cases hb : choice S key br with
    | none => rfl
    | some c =>
      cases c
      · rfl
      · exact (notSecond hb).elim

def blankTail (r₂ : ℕ) (p : Transcript) : ℝ :=
  play (shiftPolicy Q p) (fun _ => []) (fun t m => test (p++t,some m))
    (r₂+1) (fun t => test (p++t,none)) []

/-- All subsequent processing of a masked-bit packet is common for both
commitments. The transcript may still include an abort in this continuation. -/
def maskedContinuation (r₂ : ℕ) (p : Transcript) (seed : Bits S.seedWidth) (maskedBit : Bool) : ℝ :=
  let answer := List.ofFn seed ++ [maskedBit]
  exchange Q test p answer fun ack => blankTail Q test r₂ (p++[(answer,ack.val)])

theorem maskedContinuation_range (r₂ : ℕ) (p : Transcript) (seed : Bits S.seedWidth)
    (maskedBit : Bool) (bounded : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1) :
    maskedContinuation S Q test r₂ p seed maskedBit ∈ Set.Icc (0 : ℝ) 1 := by
  let answer := List.ofFn seed ++ [maskedBit]
  let future : Option (↥messages) → ℝ := fun o => match o with
    | none => test (p,some answer)
    | some ack => blankTail Q test r₂ (p++[(answer,ack.val)])
  have h (o : Option (↥messages)) : future o ∈ Set.Icc (0 : ℝ) 1 := by
    cases o with
    | none => exact bounded _
    | some ack =>
      exact play_range _ _ _ _ (fun _ _ => bounded _) (fun _ => bounded _) _ _
  change (∑ o, Q.transition p answer o * future o) ∈ Set.Icc (0 : ℝ) 1
  refine ⟨Finset.sum_nonneg (fun o _ => mul_nonneg (Q.nonneg p answer o) (h o).1), ?_⟩
  calc
    _ ≤ ∑ o, Q.transition p answer o := Finset.sum_le_sum fun o _ =>
      mul_le_of_le_one_right (Q.nonneg p answer o) (h o).2
    _ = 1 := Q.total p answer

/-- The real branch split after the adaptive key and branch replies.
The first case includes a malformed key or branch and uses blank padding.
The second case depends on the transcript and masked packet alone.
The third case transmits the full first opening before the acknowledgment. -/
def splitAfterFirst (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript) : ℝ :=
  let σ := S.sigma s
  let tape := S.senderTreeTape s
  let masked := maskWire T σ tape p
  exchange Q test p masked fun key =>
    let p₁ := p ++ [(masked,key.val)]
    let hash := hashWire S σ key.val
    exchange Q test p₁ hash fun br =>
      let p₂ := p₁ ++ [(hash,br.val)]
      match choice S key.val br.val with
      | none => exchange Q test p₂ [] (fun ack => blankTail Q test r₂ (p₂ ++ [([],ack.val)]))
      | some false => maskedContinuation S Q test r₂ p₂ (S.seed s)
          (b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn σ)))
      | some true =>
        let first := List.ofFn σ ++ T.firstOpen tape p
        exchange Q test p₂ first (fun ack => tail S T Q test b s (p₂ ++ [(first,ack.val)]))

theorem afterFirst_split (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (hp : p.length = r₁) :
    afterFirst S T Q test b s p = splitAfterFirst S T Q test b s p := by
  unfold afterFirst splitAfterFirst
  apply exchange_congr
  intro key
  apply exchange_congr
  intro br
  let σ := S.sigma s
  let tape := S.senderTreeTape s
  let p₂ := (p ++ [(maskWire T σ tape p,key.val)]) ++ [(hashWire S σ key.val,br.val)]
  let a := choiceWire S T σ (S.seed s) tape b p key.val br.val
  change exchange Q test p₂ a (fun ack => tail S T Q test b s (p₂++[(a,ack.val)])) = _
  have blank (answer : Message) (ack : ↥messages) (hn : choice S key.val br.val ≠ some true) :
      tail S T Q test b s (p₂++[(answer,ack.val)]) =
        blankTail Q test r₂ (p₂++[(answer,ack.val)]) := by
    have h : S.recordedFirst T (p₂++[(answer,ack.val)]) = none := by
      simpa only [p₂, List.append_assoc, List.cons_append, List.nil_append] using
        no_record S T σ tape p hp key.val br.val answer ack.val hn
    simp only [tail, h, blankTail]
    rfl
  cases hb : choice S key.val br.val with
  | none =>
    change exchange Q test p₂ a (fun ack => tail S T Q test b s (p₂++[(a,ack.val)])) =
      exchange Q test p₂ [] (fun ack => blankTail Q test r₂ (p₂++[([],ack.val)]))
    have ha : a = [] := by simp [a, choiceWire, hb]
    rw [ha]
    exact exchange_congr Q test _ _ _ _ (fun ack => blank [] ack (by simp [hb]))
  | some c =>
    cases c
    · let maskedBit := b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn σ))
      let word := List.ofFn (S.seed s) ++ [maskedBit]
      change exchange Q test p₂ a (fun ack => tail S T Q test b s (p₂++[(a,ack.val)])) =
        exchange Q test p₂ word (fun ack => blankTail Q test r₂ (p₂++[(word,ack.val)]))
      have ha : a = word := by simp [a, choiceWire, hb, word, maskedBit]
      rw [ha]
      exact exchange_congr Q test _ _ _ _ (fun ack => blank word ack (by simp [hb]))
    · let opening := List.ofFn σ ++ T.firstOpen tape p
      change exchange Q test p₂ a (fun ack => tail S T Q test b s (p₂++[(a,ack.val)])) =
        exchange Q test p₂ opening (fun ack => tail S T Q test b s (p₂++[(opening,ack.val)]))
      have ha : a = opening := by simp [a, choiceWire, hb, opening]
      rw [ha]

/-- The weighted differences in the masked and opening branches. -/
def selectedGap (b c : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript) : ℝ :=
      let σ := S.sigma s
      let tape := S.senderTreeTape s
      let masked := maskWire T σ tape p
      ∑ key : ↥messages, Q.transition p masked (some key) *
        (let p₁ := p ++ [(masked,key.val)]
         let hash := hashWire S σ key.val
         ∑ br : ↥messages, Q.transition p₁ hash (some br) *
           (let p₂ := p₁ ++ [(hash,br.val)]
            match choice S key.val br.val with
            | none => 0
            | some false =>
              let pad := H.bitHash (List.ofFn (S.seed s)) (List.ofFn σ)
              maskedContinuation S Q test r₂ p₂ (S.seed s) (b.xor pad) -
                maskedContinuation S Q test r₂ p₂ (S.seed s) (c.xor pad)
            | some true =>
              let first := List.ofFn σ ++ T.firstOpen tape p
              ∑ ack : ↥messages, Q.transition p₂ first (some ack) *
                (tail S T Q test b s (p₂ ++ [(first,ack.val)]) -
                 tail S T Q test c s (p₂ ++ [(first,ack.val)]))))

/-- Both original transition weights survive the bit comparison. Early
aborts and invalid replies cancel because their continuations are common. -/
theorem afterFirst_sub (b c : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (hp : p.length = r₁) :
    afterFirst S T Q test b s p - afterFirst S T Q test c s p =
      selectedGap S T Q test b c s p := by
  rw [afterFirst_split S T Q test b s p hp, afterFirst_split S T Q test c s p hp]
  unfold splitAfterFirst selectedGap
  rw [exchange_sub]
  apply Finset.sum_congr rfl
  intro key _
  congr 1
  rw [exchange_sub]
  apply Finset.sum_congr rfl
  intro br _
  congr 1
  cases h : choice S key.val br.val with
  | none => exact sub_self _
  | some selected =>
    cases selected
    · rfl
    · simpa only [h] using exchange_sub Q test _ _ _ _

/-- The unnormalized masked-branch score after a fixed first view and
private output. Only legal keys followed by the masked branch contribute. -/
def maskedBranchScore (r₂ : ℕ) (b : Bool) (p : Transcript) (d σ : Bits (input+1))
    (seed : Bits S.seedWidth) : ℝ :=
  let masked := List.ofFn (maskString d σ)
  ∑ key : ↥messages, Q.transition p masked (some key) *
    (let p₁ := p ++ [(masked,key.val)]
     let hash := hashWire S σ key.val
     ∑ br : ↥messages, Q.transition p₁ hash (some br) *
       if choice S key.val br.val = some false then
         maskedContinuation S Q test r₂ (p₁ ++ [(hash,br.val)]) seed
           (b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ)))
       else 0)

/-- The exact checked second-tree continuation carries the original key,
branch, and acknowledgment probability. -/
def openedBranchGap (b c : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript) : ℝ :=
  let σ := S.sigma s
  let tape := S.senderTreeTape s
  let masked := maskWire T σ tape p
  ∑ key : ↥messages, Q.transition p masked (some key) *
    (let p₁ := p ++ [(masked,key.val)]
     let hash := hashWire S σ key.val
     ∑ br : ↥messages, Q.transition p₁ hash (some br) *
       if choice S key.val br.val = some true then
         let p₂ := p₁ ++ [(hash,br.val)]
         let first := List.ofFn σ ++ T.firstOpen tape p
         ∑ ack : ↥messages, Q.transition p₂ first (some ack) *
           (tail S T Q test b s (p₂ ++ [(first,ack.val)]) -
            tail S T Q test c s (p₂ ++ [(first,ack.val)]))
       else 0)

theorem selectedGap_split (b c : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript) :
    selectedGap S T Q test b c s p =
      maskedBranchScore S Q test r₂ b p (T.firstPrivate (S.senderTreeTape s) p) (S.sigma s) (S.seed s) -
      maskedBranchScore S Q test r₂ c p (T.firstPrivate (S.senderTreeTape s) p) (S.sigma s) (S.seed s) +
      openedBranchGap S T Q test b c s p := by
  simp only [selectedGap, maskedBranchScore, openedBranchGap, maskWire,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← mul_sub, ← mul_add]
  apply Finset.sum_congr rfl
  intro key _
  congr 1
  apply Finset.sum_congr rfl
  intro br _
  congr 1
  cases result : choice S key.val br.val with
  | none => simp
  | some b => cases b <;> simp

private theorem tail_actual (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (hp : p.length = r₁ + 3) :
    play Q (S.sendWire T b s) (fun t m => test (t,some m)) (r₂+1) (fun t => test (t,none)) p =
      tail S T Q test b s p := by
  simpa only [List.append_nil, tail] using
    (play_shift Q (S.sendWire T b s) (tailWire T (S.recordedFirst T p) (S.senderTreeTape s) b)
      (fun t m => test (t,some m)) (fun t => test (t,none)) p [] (r₂+1) (r₂+1) (by simp)
      (fun t => send_tail S T b s p t hp))

private theorem after_actual (b : Bool) (s : Bits (S.senderCoins sender)) (p : Transcript)
    (hp : p.length = r₁) :
    play Q (S.sendWire T b s) (fun t m => test (t,some m))
      ((r₂+1)+3) (fun t => test (t,none)) p = afterFirst S T Q test b s p := by
  let m := maskWire T (S.sigma s) (S.senderTreeTape s) p
  let run := play Q (S.sendWire T b s) (fun t m => test (t,some m))
  change exchange Q test p (S.sendWire T b s p)
    (fun key => run ((r₂+1)+2) (fun t => test (t,none)) (p++[(S.sendWire T b s p,key.val)])) = _
  rw [send_mask S T b s p hp]
  apply exchange_congr
  intro key
  let p₁ := p++[(m,key.val)]
  let h := hashWire S (S.sigma s) key.val
  change exchange Q test p₁ (S.sendWire T b s p₁)
    (fun br => run ((r₂+1)+1) (fun t => test (t,none)) (p₁++[(S.sendWire T b s p₁,br.val)])) =
      exchange Q test p₁ h _
  rw [show S.sendWire T b s p₁ = h from send_hash S T b s p hp key.val]
  apply exchange_congr
  intro br
  let p₂ := p₁++[(h,br.val)]
  let a := choiceWire S T (S.sigma s) (S.seed s) (S.senderTreeTape s) b p key.val br.val
  change exchange Q test p₂ (S.sendWire T b s p₂)
    (fun ack => run (r₂+1) (fun t => test (t,none)) (p₂++[(S.sendWire T b s p₂,ack.val)])) =
      exchange Q test p₂ a _
  have hchoice : S.sendWire T b s p₂ = a := by
    simpa only [p₂, p₁, m, h, a, List.append_assoc, List.singleton_append] using
      send_choice S T b s p hp key.val br.val
  rw [hchoice]
  apply exchange_congr
  intro ack
  exact tail_actual S T Q test b s _ (by simp [p₂,p₁,hp])

/-- For a fixed tape the chronological tree/branch replay is the actual
copy sender against any adaptive receiver policy. -/
theorem wire_replay (b : Bool) (s : Bits (S.senderCoins sender)) :
    play Q ((S.copyCode T).send b s) (fun t m => test (t,some m))
      (CopySetup.rounds (r₁:=r₁) (r₂:=r₂)) (fun t => test (t,none)) [] =
    play Q (T.firstSend (S.senderTreeTape s)) (fun t m => test (t,some m)) r₁
      (afterFirst S T Q test b s) [] := by
  let send := S.sendWire T b s
  have length : CopySetup.rounds (r₁:=r₁) (r₂:=r₂) = r₁ + ((r₂+1)+3) := by
    unfold CopySetup.rounds
    omega
  change play Q send (fun t m => test (t,some m)) _ (fun t => test (t,none)) [] = _
  rw [length, play_append]
  refine (play_sender_eq Q send (T.firstSend (S.senderTreeTape s)) _ _ r₁ [] ?_).trans ?_
  · intro t _ ht
    exact send_first S T b s t (by simpa using ht)
  · apply play_finish_eq
    intro p hp
    exact after_actual S T Q test b s p (by simpa using hp)

/-- The tested score of the actual wire transcript equals chronological replay
averaged over its actual uniform sender tape. -/
theorem transcript_score_replay (n : ℕ) (b : Bool) :
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n b u *
      test (output u.val)) =
    mean (fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun t m => test (t,some m)) r₁
        (afterFirst S T Q test b s) []) := by
  rw [← mean_play Q (protocol S T) n b test]
  exact mean_congr _ _ (wire_replay S T Q test b)

/-- The same identity with the three cases exposed at the branch reply. -/
theorem transcript_score_split (n : ℕ) (b : Bool) :
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n b u *
      test (output u.val)) =
    mean (fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun t m => test (t,some m)) r₁
        (splitAfterFirst S T Q test b s) []) := by
  rw [transcript_score_replay S T Q test n b]
  apply mean_congr
  intro s
  apply play_finish_eq
  intro p hp
  exact afterFirst_split S T Q test b s p (by simpa using hp)

/-- The wire tape realizes independent draws of the pad, masking seed, and
the tree's private tape. Only the masked response reads the masking seed. -/
theorem transcript_score_independent (n : ℕ) (b : Bool) :
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n b u *
      test (output u.val)) =
    mean (fun σ : Bits (input+1) => mean (fun seed : Bits S.seedWidth =>
      mean (fun tape : Bits sender =>
        play Q (T.firstSend tape) (fun t m => test (t,some m)) r₁
          (splitAfterFirst S T Q test b (S.senderTapeEquiv.symm (σ,seed,tape))) []))) := by
  rw [transcript_score_split S T Q test n b]
  let score : Bits (input+1) × Bits S.seedWidth × Bits sender → ℝ := fun z =>
    play Q (T.firstSend z.2.2) (fun t m => test (t,some m)) r₁
      (splitAfterFirst S T Q test b (S.senderTapeEquiv.symm z)) []
  calc
    _ = mean (fun s => score (S.senderTapeEquiv s)) := by
      apply mean_congr
      intro s
      have ht : (S.senderTapeEquiv s).2.2 = S.senderTreeTape s := rfl
      dsimp only [score]
      rw [S.senderTapeEquiv.symm_apply_apply, ht]
    _ = mean score := mean_through S.senderTapeEquiv score
    _ = _ := by
      rw [mean_prod]
      apply mean_congr
      intro σ
      exact mean_prod (fun z => score (σ,z))

private theorem play_sub (send : Transcript → Message) (abort : Transcript → Message → ℝ)
    (finishA finishB : Transcript → ℝ) (k : ℕ) (p : Transcript) :
    play Q send abort k finishA p - play Q send abort k finishB p =
      play Q send (fun _ _ => 0) k (fun t => finishA t - finishB t) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [play, play, play, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    rintro (_ | r) _
    · simp
    · rw [← mul_sub]
      exact congrArg (Q.transition p (send p) (some r) * ·) (ih _)

/-- The complete tested transcript gap retains exactly the original weights
of the two selected continuations. Abort before completion of the common
first phase makes no contribution to this signed difference. -/
theorem transcript_score_sub (n : ℕ) (b c : Bool) :
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n b u *
      test (output u.val)) -
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n c u *
      test (output u.val)) =
    mean (fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
        (selectedGap S T Q test b c s) []) := by
  rw [transcript_score_replay S T Q test n b, transcript_score_replay S T Q test n c]
  have mean_sub (f g : Bits (S.senderCoins sender) → ℝ) :
      mean f - mean g = mean (fun x => f x - g x) := by
    simp only [mean, Finset.sum_sub_distrib, mul_sub]
  rw [mean_sub]
  apply mean_congr
  intro s
  rw [play_sub]
  apply play_finish_eq
  intro p hp
  exact afterFirst_sub S T Q test b c s p (by simpa using hp)

end Replay

section FirstLaw

variable {messages : Finset Message} (Q : ReplyPolicy messages)

/-- A weighted prefix on a fixed reply path. An abort carries no weight
in the law of completed first phases. -/
def weightedPrefix (send : Transcript → Message) : (k : ℕ) → Transcript →
    ReplyPath (↥messages) k → Transcript × ℝ
  | 0, p, _ => (p,1)
  | _+1, p, none => (p,0)
  | k+1, p, some (reply, rest) =>
      let message := send p
      let (trace,mass) := weightedPrefix send k (p++[(message,reply.val)]) rest
      (trace, Q.transition p message (some reply) * mass)

theorem play_weightedPrefix (send : Transcript → Message) (finish : Transcript → ℝ)
    (k : ℕ) (p : Transcript) :
    play Q send (fun _ _ => 0) k finish p =
      ∑ path : ReplyPath (↥messages) k,
        let (trace,mass) := weightedPrefix Q send k p path
        mass * finish trace := by
  induction k generalizing p with
  | zero =>
    change finish p = ∑ _ : Unit, (1 : ℝ) * finish p
    simp
  | succ k ih =>
    rw [play, Fintype.sum_option]
    change _ = ∑ path : Option (↥messages × ReplyPath (↥messages) k), _
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [weightedPrefix, mul_zero, zero_mul, zero_add, ih, Finset.mul_sum, mul_assoc]

theorem weightedPrefix_nonneg (send : Transcript → Message) (k : ℕ) (p : Transcript)
    (path : ReplyPath (↥messages) k) : 0 ≤ (weightedPrefix Q send k p path).2 := by
  induction k generalizing p with
  | zero => exact zero_le_one
  | succ k ih =>
    change Option (↥messages × ReplyPath (↥messages) k) at path
    rcases path with _ | ⟨r,path⟩
    · exact le_rfl
    · simpa only [weightedPrefix] using
        mul_nonneg (Q.nonneg p (send p) (some r)) (ih _ path)

def FirstViews : Finset Transcript :=
  Finset.univ.image fun tapePath : Bits sender × ReplyPath (↥messages) r₁ =>
    (weightedPrefix Q (T.firstSend tapePath.1) r₁ [] tapePath.2).1

def firstRun (tape : Bits sender) (path : ReplyPath (↥messages) r₁) :=
  weightedPrefix Q (T.firstSend tape) r₁ [] path

def firstView (tape : Bits sender) (path : ReplyPath (↥messages) r₁) : ↥(FirstViews T Q) :=
  ⟨(firstRun T Q tape path).1, Finset.mem_image_of_mem _ (Finset.mem_univ (tape,path))⟩

/-- The first public transcript and private output under the actual first
sender, with original weights and with first-phase aborts removed. -/
def firstPrior (z : ↥(FirstViews T Q) × Bits (input+1)) : ℝ :=
  mean fun tape : Bits sender => ∑ path : ReplyPath (↥messages) r₁,
    let v := firstView T Q tape path
    if (v,T.firstPrivate tape v.val) = z then (firstRun T Q tape path).2 else 0

theorem firstPrior_nonneg (z : ↥(FirstViews T Q) × Bits (input+1)) :
    0 ≤ firstPrior T Q z := by
  unfold firstPrior mean
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun tape _ => ?_)
  refine Finset.sum_nonneg fun path _ => ?_
  dsimp only
  split
  · exact weightedPrefix_nonneg Q _ _ _ _
  · exact le_rfl

theorem firstPrior_expectation (f : ↥(FirstViews T Q) × Bits (input+1) → ℝ) :
    (∑ z, firstPrior T Q z * f z) =
      mean (fun tape : Bits sender => ∑ path : ReplyPath (↥messages) r₁,
        let v := firstView T Q tape path
        (firstRun T Q tape path).2 * f (v,T.firstPrivate tape v.val)) := by
  classical
  simp only [firstPrior, mul_comm _ (f _), ← mean_mul, ← mean_sum]
  apply mean_congr
  intro tape
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  let v := firstView T Q tape path
  let z := (v,T.firstPrivate tape v.val)
  rw [Finset.sum_eq_single z]
  · simp [z, v, mul_comm]
  · intro x _ hx
    simp [z, v, Ne.symm hx]
  · simp

/-- The actual marginal weight of each public first view. -/
def firstViewMass (v : ↥(FirstViews T Q)) : ℝ :=
  ∑ d : Bits (input+1), firstPrior T Q (v,d)

theorem firstViewMass_nonneg (v : ↥(FirstViews T Q)) : 0 ≤ firstViewMass T Q v :=
  Finset.sum_nonneg fun _ _ => firstPrior_nonneg T Q _

theorem firstViewMass_total : ∑ v, firstViewMass T Q v ≤ 1 := by
  unfold firstViewMass
  rw [← Fintype.sum_prod_type]
  calc
    _ = ∑ z, firstPrior T Q z * 1 := by simp only [mul_one]
    _ = _ := firstPrior_expectation T Q (fun _ => 1)
    _ ≤ mean (fun _ : Bits sender => 1) := by
      unfold mean
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro tape _
      have h := (play_range Q (T.firstSend tape) (fun _ _ => 0) (fun _ => 1)
        (fun _ _ => by simp) (fun _ => by simp) r₁ []).2
      rw [play_weightedPrefix] at h
      exact h
    _ = 1 := mean_const _ _

/-- The masked lane of the actual first-phase replay is an expectation
over its computed finite first-view/private-output law. -/
theorem maskedBranch_expectation (test : Outcome → ℝ) (b : Bool) (σ : Bits (input+1))
    (seed : Bits S.seedWidth) :
    (∑ z, firstPrior T Q z * maskedBranchScore S Q test r₂ b z.1.val z.2 σ seed) =
      mean (fun tape : Bits sender => play Q (T.firstSend tape) (fun _ _ => 0) r₁
        (fun p => maskedBranchScore S Q test r₂ b p (T.firstPrivate tape p) σ seed) []) := by
  rw [firstPrior_expectation]
  apply mean_congr
  intro tape
  rw [play_weightedPrefix]
  apply Finset.sum_congr rfl
  intro path _
  change (firstRun T Q tape path).2 *
    maskedBranchScore S Q test r₂ b (firstRun T Q tape path).1
      (T.firstPrivate tape (firstRun T Q tape path).1) σ seed =
      (match firstRun T Q tape path with
       | (trace,mass) => mass * maskedBranchScore S Q test r₂ b trace
          (T.firstPrivate tape trace) σ seed)
  cases firstRun T Q tape path
  rfl

/-- Original-weight score of the masked branch, computed from the finite
first-phase law and the two independent fresh sender draws. -/
def maskedBranchMean (test : Outcome → ℝ) (b : Bool) : ℝ :=
  mean fun σ : Bits (input+1) => mean fun seed : Bits S.seedWidth =>
    ∑ z, firstPrior T Q z * maskedBranchScore S Q test r₂ b z.1.val z.2 σ seed

private theorem maskedBranchMean_wire (test : Outcome → ℝ) (b : Bool) :
    (mean fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
        (fun p => maskedBranchScore S Q test r₂ b p (T.firstPrivate (S.senderTreeTape s) p)
          (S.sigma s) (S.seed s)) []) = maskedBranchMean S T Q test b := by
  let score : Bits (input+1) × Bits S.seedWidth × Bits sender → ℝ := fun z =>
    play Q (T.firstSend z.2.2) (fun _ _ => 0) r₁
      (fun p => maskedBranchScore S Q test r₂ b p (T.firstPrivate z.2.2 p) z.1 z.2.1) []
  change (mean fun s => score (S.senderTapeEquiv s)) = _
  rw [mean_through, mean_prod]
  apply mean_congr
  intro σ
  rw [mean_prod]
  apply mean_congr
  intro seed
  exact (maskedBranch_expectation S T Q test b σ seed).symm

private theorem play_add (send : Transcript → Message) (f g : Transcript → ℝ)
    (k : ℕ) (p : Transcript) :
    play Q send (fun _ _ => 0) k (fun t => f t + g t) p =
      play Q send (fun _ _ => 0) k f p + play Q send (fun _ _ => 0) k g p := by
  have h := play_sub Q send (fun _ _ => 0) (fun t => f t + g t) g k p
  simp only [add_sub_cancel_right] at h
  linarith

/-- The actual tested transcript gap splits into the masked packet mean and
the original-weight checked second-tree continuation. -/
theorem transcript_score_sub_branches (test : Outcome → ℝ) (n : ℕ) (b c : Bool) :
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n b u *
      test (output u.val)) -
    (∑ u : Label (protocol S T) n Q.receiver, probability (protocol S T) Q.receiver n c u *
      test (output u.val)) =
    maskedBranchMean S T Q test b - maskedBranchMean S T Q test c +
      mean (fun s : Bits (S.senderCoins sender) =>
        play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
          (openedBranchGap S T Q test b c s) []) := by
  rw [transcript_score_sub, ← maskedBranchMean_wire S T Q test b, ← maskedBranchMean_wire S T Q test c]
  let wireScore (s : Bits (S.senderCoins sender)) (d : Bool) (p : Transcript) :=
    maskedBranchScore S Q test r₂ d p (T.firstPrivate (S.senderTreeTape s) p) (S.sigma s) (S.seed s)
  let firstPlay (s : Bits (S.senderCoins sender)) (f : Transcript → ℝ) :=
    play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁ f []
  change (mean fun s => firstPlay s (selectedGap S T Q test b c s)) =
    mean (fun s => firstPlay s (wireScore s b)) - mean (fun s => firstPlay s (wireScore s c)) +
      mean (fun s => firstPlay s (openedBranchGap S T Q test b c s))
  have combine (f g h : Bits (S.senderCoins sender) → ℝ) :
      mean f - mean g + mean h = mean (fun s => f s - g s + h s) := by
    simp only [mean, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_sub]
  rw [combine]
  apply mean_congr
  intro s
  dsimp only [firstPlay]
  rw [play_sub, ← play_add]
  apply play_finish_eq
  intro p _
  exact selectedGap_split S T Q test b c s p

end FirstLaw

section PacketPolicy

variable {messages : Finset Message} (Q : ReplyPolicy messages)

def packetKey (key : Message) : Bits S.keyWidth :=
  (InteractiveHashing.decodeBits S.keyWidth key).getD (fun _ => false)

def packetHash (k : Bits S.keyWidth) (σ : Bits (input+1)) : Bits S.outputWidth :=
  fun i => (H.targetHash (List.ofFn k) (List.ofFn σ)).get (Fin.cast (S.hashWidth k σ).symm i)

@[simp] theorem packetHash_encode (k : Bits S.keyWidth) (σ : Bits (input+1)) :
    List.ofFn (packetHash S k σ) = H.targetHash (List.ofFn k) (List.ofFn σ) := by
  unfold packetHash
  rw [← List.ofFn_congr (S.hashWidth k σ), List.ofFn_get]

private theorem selectedWeight_range (p : Transcript) (m : Message) (keep : ↥messages → Prop)
    [DecidablePred keep] :
    (∑ r : ↥messages, if keep r then Q.transition p m (some r) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  have total : Q.transition p m none + ∑ r : ↥messages, Q.transition p m (some r) = 1 := by
    simpa only [Fintype.sum_option] using Q.total p m
  refine ⟨Finset.sum_nonneg (fun r _ => by split; exacts [Q.nonneg .., le_rfl]), ?_⟩
  calc
    _ ≤ ∑ r : ↥messages, Q.transition p m (some r) :=
      Finset.sum_le_sum fun r _ => by split; exacts [le_rfl, Q.nonneg ..]
    _ ≤ 1 := by linarith [Q.nonneg p m none]

/-- The actual adaptive policy read by the masked packet: invalid keys
carry no mass, and only the singleton false reply selects this branch. -/
def packetPolicy : AdaptiveMask.Policy (↥(FirstViews T Q) × Bits (input+1))
    (↥messages) (Bits S.outputWidth) where
  key c key := if InteractiveHashing.decodeBits S.keyWidth key.val ≠ none then
    Q.transition c.1.val (List.ofFn c.2) (some key) else 0
  key_pos c key := by split; exacts [Q.nonneg .., le_rfl]
  key_mass c := (selectedWeight_range Q _ _ _).2
  keep c key image := ∑ br : ↥messages, if br.val = [false] then
    Q.transition (c.1.val ++ [(List.ofFn c.2,key.val)]) (List.ofFn image) (some br) else 0
  keep_range c key image := selectedWeight_range Q _ _ _

def packetTest (test : Outcome → ℝ)
    (z : (↥(FirstViews T Q) × Bits (input+1)) × (↥messages) × Bits S.outputWidth ×
      Bits S.seedWidth × Bool) : ℝ :=
  let (view, key, image, seed, maskedBit) := z
  let p := view.1.val ++ [(List.ofFn view.2,key.val)] ++ [(List.ofFn image,[false])]
  maskedContinuation S Q test r₂ p seed maskedBit

theorem packetTest_range (test : Outcome → ℝ) (bounded : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1)
    (z : (↥(FirstViews T Q) × Bits (input+1)) × (↥messages) × Bits S.outputWidth ×
      Bits S.seedWidth × Bool) : packetTest S T Q test z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases z with ⟨view,key,image,seed,b⟩
  exact maskedContinuation_range S Q test _ _ _ _ bounded

private theorem choice_masked (key br : Message) {k : Bits S.keyWidth}
    (hk : InteractiveHashing.decodeBits S.keyWidth key = some k) :
    choice S key br = some false ↔ br = [false] := by
  cases br with
  | nil => simp [choice, hk]
  | cons b rest => cases rest <;> cases b <;> simp [choice, hk]

theorem maskedBranchScore_policy (test : Outcome → ℝ) (b : Bool) (v : ↥(FirstViews T Q))
    (d σ : Bits (input+1)) (seed : Bits S.seedWidth) :
    maskedBranchScore S Q test r₂ b v.val d σ seed =
      ∑ key : ↥messages,
        let c := (v,maskString d σ)
        let image := packetHash S (packetKey S key.val) σ
        (packetPolicy S T Q).key c key * ((packetPolicy S T Q).keep c key image *
          packetTest S T Q test (c,key,image,seed,b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ)))) := by
  unfold maskedBranchScore
  apply Finset.sum_congr rfl
  intro key _
  cases hk : InteractiveHashing.decodeBits S.keyWidth key.val with
  | none => simp [packetPolicy, hk, choice]
  | some k =>
    simp only [packetPolicy, hk, packetKey, Option.getD_some,
      packetTest, packetHash_encode, hashWire, Option.map_some]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro br _
    rw [if_congr (choice_masked S key.val br.val hk) rfl rfl]
    by_cases h : br.val = [false]
    · simp only [h, ite_true]
    · simp only [h, ite_false, mul_zero, zero_mul]

end PacketPolicy

private theorem tested_implies_bound (P : BitProtocol) (n : ℕ) {ε : ℝ}
    (tested : ∀ {messages : Finset Message} (Q : ReplyPolicy messages) (test : Outcome → ℝ),
      (∀ z, test z ∈ Set.Icc (0 : ℝ) 1) →
      |(∑ u : Label P n Q.receiver, probability P Q.receiver n false u * test (output u.val)) -
       (∑ u : Label P n Q.receiver, probability P Q.receiver n true u * test (output u.val))| ≤ ε) :
    ClassicalTranscriptBound P n (ENNReal.ofReal ε) := by
  classical
  intro messages Q U
  let difference (u : Label P n Q.receiver) :=
    probability P Q.receiver n false u - probability P Q.receiver n true u
  let test (z : Outcome) : ℝ :=
    if ∃ u : Label P n Q.receiver, output u.val = z ∧ 0 ≤ difference u then 1 else 0
  have evaluated (u : Label P n Q.receiver) :
      test (output u.val) = if 0 ≤ difference u then 1 else 0 := by
    unfold test
    congr 1
    apply propext
    constructor
    · rintro ⟨v, hv, hd⟩
      have equal : v = u := Subtype.ext (output_injective _ hv)
      exact equal ▸ hd
    · exact fun h => ⟨u,rfl,h⟩
  have gap := tested Q test (by intro z; unfold test; split <;> norm_num)
  rw [← Finset.sum_sub_distrib] at gap
  simp_rw [evaluated, ← sub_mul] at gap
  change |∑ u, difference u * (if 0 ≤ difference u then 1 else 0)| ≤ ε at gap
  have balanced : ∑ u, difference u = 0 := by
    simp only [difference, Finset.sum_sub_distrib, sum_probability, sub_self]
  have contribution (u : Label P n Q.receiver) :
      2 * (difference u * (if 0 ≤ difference u then 1 else 0)) = |difference u| + difference u := by
    by_cases h : 0 ≤ difference u
    · simp [h, abs_of_nonneg, two_mul]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have complete : 2 * (∑ u, difference u * (if 0 ≤ difference u then 1 else 0)) =
      ∑ u, |difference u| := by
    rw [Finset.mul_sum]
    simp only [contribution, Finset.sum_add_distrib, balanced, add_zero]
  have distance : (∑ u, |difference u|) / 2 ≤ ε := by
    linarith only [le_abs_self (∑ u, difference u * (if 0 ≤ difference u then 1 else 0)), gap, complete]
  let support := terminalLabels P n Q.receiver
  let f (u : PublicTrace (↥messages) (P.rounds n)) :=
    |transcriptMass P n messages Q false u - transcriptMass P n messages Q true u|
  have excluded (u) (h : u ∉ support) : f u = 0 := by
    simp [f, Q.mass_off_support P n _ u h]
  have restrict : ∑ u ∈ U, f u ≤ ∑ u, |difference u| := by
    calc
      _ = ∑ u ∈ U ∩ support, f u := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left (fun u hU hu =>
          excluded u (fun h => hu (Finset.mem_inter.mpr ⟨hU, h⟩)))
      _ ≤ ∑ u ∈ support, f u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
      _ = _ := by rw [← Finset.sum_attach]; simp [support, f, difference, Q.probability]
  apply ENNReal.ofReal_le_ofReal
  change (∑ u : ↥U, f u.val) / 2 ≤ ε
  have lift : (∑ u : ↥U, f u.val) = ∑ u ∈ U, f u := Finset.sum_attach U f
  rw [lift]
  exact (div_le_div_of_nonneg_right restrict (by norm_num)).trans distance

section Hiding

variable {messages : Finset Message} (Q : ReplyPolicy messages)

def packetBitHash (seed : Bits S.seedWidth) (σ : Bits (input+1)) : Bool :=
  H.bitHash (List.ofFn seed) (List.ofFn σ)

theorem maskedBranchMean_packet (test : Outcome → ℝ) (b : Bool) :
    maskedBranchMean S T Q test b = ∑ z,
      AdaptiveMask.branch (packetPolicy S T Q) (fun k => packetHash S (packetKey S k.val))
        (packetBitHash S) (firstPrior T Q) b z * packetTest S T Q test z := by
  rw [PacketExpectation.branch_expectation]
  unfold maskedBranchMean
  apply mean_congr
  intro σ
  apply mean_congr
  intro seed
  apply Finset.sum_congr rfl
  intro z _
  rw [maskedBranchScore_policy]
  rfl

theorem maskedBranch_hiding (test : Outcome → ℝ) (bounded : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1)
    {ε₁ εh : ℝ} (first : MaskHiding.totalVariation (firstPrior T Q)
      (AdaptiveMask.ideal (firstViewMass T Q)) ≤ ε₁) (herr : 0 ≤ εh)
    (hash : ∀ k : Bits S.keyWidth, MaskHiding.totalVariation
      (MaskHiding.law (packetHash S k) (packetBitHash S) false)
      (MaskHiding.law (packetHash S k) (packetBitHash S) true) ≤ εh) :
    |maskedBranchMean S T Q test false - maskedBranchMean S T Q test true| ≤ 2*ε₁ + εh := by
  rw [maskedBranchMean_packet S T Q test false, maskedBranchMean_packet S T Q test true]
  exact AdaptiveMask.branch_score (packetPolicy S T Q) (fun k => packetHash S (packetKey S k.val))
    (packetBitHash S) (firstPrior T Q) (firstViewMass T Q) (firstViewMass_nonneg T Q)
    (firstViewMass_total T Q) first herr (fun k => hash (packetKey S k.val))
    (packetTest S T Q test) (packetTest_range S T Q test bounded)

/-- One copy is hiding under the first private-output estimate, the masked
hash estimate, and the weighted checked second-phase continuation estimate. -/
theorem classicalTranscriptBound (n : ℕ) {ε₁ εh ε₂ : ℝ} (herr : 0 ≤ εh)
    (first : ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
      MaskHiding.totalVariation (firstPrior T Q) (AdaptiveMask.ideal (firstViewMass T Q)) ≤ ε₁)
    (hash : ∀ k : Bits S.keyWidth, MaskHiding.totalVariation
      (MaskHiding.law (packetHash S k) (packetBitHash S) false)
      (MaskHiding.law (packetHash S k) (packetBitHash S) true) ≤ εh)
    (second : ∀ {messages : Finset Message} (Q : ReplyPolicy messages) (test : Outcome → ℝ),
      (∀ z, test z ∈ Set.Icc (0 : ℝ) 1) →
      |mean (fun s : Bits (S.senderCoins sender) =>
        play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
          (openedBranchGap S T Q test false true s) [])| ≤ ε₂) :
    ClassicalTranscriptBound (protocol S T) n (ENNReal.ofReal (2*ε₁ + εh + ε₂)) := by
  apply tested_implies_bound
  intro messages Q test bounded
  rw [transcript_score_sub_branches]
  exact (abs_add_le _ _).trans (add_le_add (maskedBranch_hiding S T Q test bounded (first Q) herr hash)
    (second Q test bounded))

end Hiding
end
end OwfCommit.TwoPhaseReplay
