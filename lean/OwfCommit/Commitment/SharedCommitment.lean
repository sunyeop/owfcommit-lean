import OwfCommit.Arguments.Graph.GraphWire
import OwfCommit.Opening.HonestOpening
import OwfCommit.Opening.DecodedShares

/-!
# Bit commitment from repeated shares

The protocol serializes all copies into one transcript. Each accepted opening gives the same
bit in every copy of a share. Correct decoding of honest copies yields perfect correctness.
-/
namespace OwfCommit.SharedCommitment

open HonestOpening
open scoped Function

/-- One padded copy of the two-branch commitment at a fixed public length
and threshold. The only honesty equation is for this local serialization. -/
structure CopyCode (H : Primitives) (input rounds sender receiver : ℕ) where
  send : Bool → Bits sender → Transcript → Message
  reply : Bits receiver → Transcript → Message → Message
  reveal : Bool → Bits sender → Transcript → Message
  decode : Transcript → Message → Option (Copy input)
  honest : Bool → Bits sender → Bits receiver → HonestCopy H input
  decodeHonest : ∀ b s r,
    let t := (fun t =>
      let m := send b s t
      t ++ [(m, reply r t m)])^[rounds] []
    decode t (reveal b s t) = some ((honest b s r).opening b)

namespace CopyCode

variable {H input rounds sender receiver} (C : CopyCode H input rounds sender receiver)

def step (b : Bool) (s : Bits sender) (r : Bits receiver) (t : Transcript) : Transcript :=
  let m := C.send b s t
  t ++ [(m, C.reply r t m)]

def transcript (b : Bool) (s : Bits sender) (r : Bits receiver) : Transcript :=
  (C.step b s r)^[rounds] []

theorem prefix_length (b : Bool) (s : Bits sender) (r : Bits receiver) (k : ℕ) :
    ((C.step b s r)^[k] []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; simp [step, ih]

theorem transcript_length (b : Bool) (s : Bits sender) (r : Bits receiver) :
    (C.transcript b s r).length = rounds :=
  C.prefix_length b s r rounds

end CopyCode

/-- The public dimensions are shared by all the copies at a given length.
The code of a copy may depend on both its threshold and repetition indices. -/
structure Copies where
  primitives : ℕ → Primitives
  normal : ℕ → Bool
  inputPred : ℕ → ℕ
  componentsPred : ℕ → ℕ
  repetitionsPred : ℕ → ℕ
  roundsPred : ℕ → ℕ
  senderWidth : ℕ → ℕ
  receiverWidth : ℕ → ℕ
  code : (n : ℕ) → Fin (componentsPred n + 1) → Fin (repetitionsPred n + 1) →
    CopyCode (primitives n) (inputPred n) (roundsPred n + 1) (senderWidth n) (receiverWidth n)

namespace Copies

variable (C : Copies) (n : ℕ)

abbrev count : ℕ := (C.componentsPred n + 1) * (C.repetitionsPred n + 1)
abbrev span : ℕ := C.roundsPred n + 1

def pair : Fin (C.count n) ≃
    Fin (C.componentsPred n + 1) × Fin (C.repetitionsPred n + 1) :=
  finProdFinEquiv.symm

def selectedCode (i : Fin (C.count n)) :=
  C.code n (C.pair n i).1 (C.pair n i).2

def senderCoins : ℕ := C.componentsPred n + C.count n * C.senderWidth n
def receiverCoins : ℕ := C.count n * C.receiverWidth n

def other (s : Bits (C.senderCoins n)) : Bits (C.componentsPred n) :=
  fun i => s (Fin.castAdd (C.count n * C.senderWidth n) i)

def senderTape (s : Bits (C.senderCoins n)) (i : Fin (C.count n)) :
    Bits (C.senderWidth n) :=
  fun j => s (Fin.natAdd (C.componentsPred n) (finProdFinEquiv (i, j)))

def receiverTape (r : Bits (C.receiverCoins n)) (i : Fin (C.count n)) :
    Bits (C.receiverWidth n) :=
  fun j => r (finProdFinEquiv (i, j))

private def senderIndex :
    Fin (C.componentsPred n) ⊕ (Fin (C.count n) × Fin (C.senderWidth n)) ≃
      Fin (C.senderCoins n) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- The sender tape decomposes into the independent free shares and one
independent tape for each scheduled copy. -/
def senderTapeEquiv :
    Bits (C.senderCoins n) ≃ (Bits (C.componentsPred n) × (Fin (C.count n) → Bits (C.senderWidth n))) where
  toFun s := (C.other n s, C.senderTape n s)
  invFun p i := Sum.elim p.1 (fun q => p.2 q.1 q.2) ((C.senderIndex n).symm i)
  left_inv s := by
    funext i
    obtain ⟨j, rfl⟩ := (C.senderIndex n).surjective i
    change Sum.elim (C.other n s) (fun q => C.senderTape n s q.1 q.2)
      ((C.senderIndex n).symm ((C.senderIndex n) j)) = _
    rw [Equiv.symm_apply_apply]
    cases j <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      change Sum.elim p.1 (fun q => p.2 q.1 q.2)
        ((C.senderIndex n).symm ((C.senderIndex n) (.inl i))) = p.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · funext i j
      change Sum.elim p.1 (fun q => p.2 q.1 q.2)
        ((C.senderIndex n).symm ((C.senderIndex n) (.inr (i,j)))) = p.2 i j
      rw [Equiv.symm_apply_apply]
      rfl

@[simp] theorem senderTapeEquiv_fst (s : Bits (C.senderCoins n)) :
    (C.senderTapeEquiv n s).1 = C.other n s := rfl

@[simp] theorem senderTapeEquiv_snd (s : Bits (C.senderCoins n)) :
    (C.senderTapeEquiv n s).2 = C.senderTape n s := rfl

def share (b : Bool) (s : Bits (C.senderCoins n)) (i : Fin (C.count n)) : Bool :=
  honestShares b (C.other n s) (C.pair n i).1

def readCopy (t : Transcript) (i : Fin (C.count n)) : Transcript :=
  (t.drop (i.val * C.span n)).take (C.span n)

def sendCopy (b : Bool) (s : Bits (C.senderCoins n)) (t : Transcript) : Message :=
  let i := t.length / C.span n
  if hi : i < C.count n then
    let j : Fin (C.count n) := ⟨i, hi⟩
    (C.selectedCode n j).send (C.share n b s j) (C.senderTape n s j) (C.readCopy n t j)
  else []

def replyCopy (r : Bits (C.receiverCoins n)) (t : Transcript) (m : Message) : Message :=
  let i := t.length / C.span n
  if hi : i < C.count n then
    let j : Fin (C.count n) := ⟨i, hi⟩
    (C.selectedCode n j).reply (C.receiverTape n r j) (C.readCopy n t j) m
  else []

private def revealCopies (b : Bool) (s : Bits (C.senderCoins n)) (t : Transcript) : Message :=
  GraphWire.encodeVector GraphWire.frame fun (i : Fin (C.count n)) =>
    (C.selectedCode n i).reveal (C.share n b s i) (C.senderTape n s i) (C.readCopy n t i)

private def decodeCopies (t : Transcript) (w : Message) :
    Option (Opening (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) true) := do
  if t.length ≠ C.count n * C.span n then none else
    let (words, rest) ← GraphWire.parseVector GraphWire.parseFrame (C.count n) w
    if rest ≠ [] then none else
      let decode (i : Fin (C.count n)) := (C.selectedCode n i).decode (C.readCopy n t i) (words i)
      if h : ∀ i, (decode i).isSome = true then
        let copies := fun i j =>
          (decode ((C.pair n).symm (i, j))).get (h ((C.pair n).symm (i, j)))
        some (.shared (fun i => (copies i 0).bit) copies)
      else none

/-- Opening bytes for one copy, parsed from the same framed vector as the verifier. -/
def copyWitness (w : Message) (i : Fin (C.count n)) : Option Message := do
  let (words,rest) ← GraphWire.parseVector GraphWire.parseFrame (C.count n) w
  if rest = [] then some (words i) else none

private def decodeDirect (t : Transcript) (w : Message) :
    Option (Opening (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) false) :=
  match t, w with
  | [([b], [])], [] => some (.direct b)
  | _, _ => none

private def decodeAt (normal : Bool) (t : Transcript) (w : Message) :
    Option (Opening (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) normal) := by
  cases normal
  · exact C.decodeDirect n t w
  · exact C.decodeCopies n t w

def decode (t : Transcript) (w : Message) :
    Option (Opening (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) (C.normal n)) :=
  C.decodeAt n (C.normal n) t w

def protocol : BitProtocol where
  rounds n := if C.normal n then C.count n * C.span n else 1
  senderCoins := C.senderCoins
  receiverCoins := C.receiverCoins
  send n b s t := if C.normal n then C.sendCopy n b s t else [b]
  reply n r t m := if C.normal n then C.replyCopy n r t m else []
  openBit n b s t := if C.normal n then C.revealCopies n b s t else []
  verify n t b w := ((C.decode n t w).map (fun data => data.verify (C.primitives n) b)).getD false

theorem verified_copy_share (normal : C.normal n = true) (t : Transcript) (b : Bool) (w : Message)
    (ok : C.protocol.verify n t b w = true) (i : Fin (C.count n)) :
    ∃ word copy, C.copyWitness n w i = some word ∧
      (C.selectedCode n i).decode (C.readCopy n t i) word = some copy ∧ copy.verify (C.primitives n) = true ∧
      ((C.decode n t w).bind fun data => (List.ofFn data.shareVector)[(C.pair n i).1.val]?) = some copy.bit ∧
      ∀ j : Fin (C.count n), (C.pair n j).1 = (C.pair n i).1 →
        ∃ other alt, C.copyWitness n w j = some other ∧
          (C.selectedCode n j).decode (C.readCopy n t j) other = some alt ∧ alt.bit = copy.bit := by
  let accept := fun mode => ((C.decodeAt n mode t w).map (Opening.verify (C.primitives n) b)).getD false
  change accept (C.normal n) = true at ok
  rw [normal] at ok
  change ((C.decodeCopies n t w).map (Opening.verify (C.primitives n) b)).getD false = true at ok
  unfold decodeCopies at ok
  by_cases len : t.length = C.count n * C.span n
  · simp only [len, ne_eq, not_true_eq_false, ite_false] at ok
    cases hp : GraphWire.parseVector GraphWire.parseFrame (C.count n) w with
    | none => simp [hp] at ok
    | some pair =>
      obtain ⟨ws,rest⟩ := pair
      by_cases empty : rest = []
      · subst rest
        let read := fun j : Fin (C.count n) => (C.selectedCode n j).decode (C.readCopy n t j) (ws j)
        by_cases allOk : ∀ j, (read j).isSome = true
        · let val := fun j => (read j).get (allOk j)
          have hv (j) : read j = some (val j) := (Option.some_get (allOk j)).symm
          have checked : ∀ a l, (val ((C.pair n).symm (a,l))).bit = (val ((C.pair n).symm (a,0))).bit ∧
              (val ((C.pair n).symm (a,l))).verify (C.primitives n) = true := by
            have allReads : ∀ j, ((C.selectedCode n j).decode (C.readCopy n t j) (ws j)).isSome = true := allOk
            simp [hp,allReads,Opening.verify] at ok
            exact ok.2
          have good (j) : (val j).bit = (val ((C.pair n).symm ((C.pair n j).1,0))).bit ∧
              (val j).verify (C.primitives n) = true := by simpa using checked (C.pair n j).1 (C.pair n j).2
          refine ⟨ws i,val i,by simp [copyWitness,hp],hv i,(good i).2,?_,?_⟩
          · let atMode (m : Bool) :=
                (C.decodeAt n m t w).bind fun data => (List.ofFn data.shareVector)[(C.pair n i).1.val]?
            change atMode (C.normal n) = _
            rw [normal]
            change (C.decodeCopies n t w).bind _ = _
            have allReads : ∀ j, ((C.selectedCode n j).decode (C.readCopy n t j) (ws j)).isSome = true := allOk
            let shares := fun a => (val ((C.pair n).symm (a,0))).bit
            have decoded : C.decodeCopies n t w =
                some (.shared shares (fun a l => val ((C.pair n).symm (a,l)))) := by
              simp [decodeCopies,len,hp,allReads,shares,read,val]
            rw [decoded]
            change (List.ofFn shares)[(C.pair n i).1.val]? = some (val i).bit
            rw [getElem?_pos _ _ (by simpa only [List.length_ofFn] using (C.pair n i).1.isLt),
              List.getElem_ofFn]
            exact congrArg some (good i).1.symm
          intro j same
          exact ⟨ws j,val j,by simp [copyWitness,hp],hv j,(good j).1.trans (same ▸ (good i).1.symm)⟩
        · simp [hp,show ¬∀ j, ((C.selectedCode n j).decode (C.readCopy n t j) (ws j)).isSome = true from allOk] at ok
      · simp [hp,empty] at ok
  · simp [len] at ok

theorem verified_copy (normal : C.normal n = true) (t : Transcript) (b : Bool) (w : Message)
    (ok : C.protocol.verify n t b w = true) (i : Fin (C.count n)) :
    ∃ word copy, C.copyWitness n w i = some word ∧
      (C.selectedCode n i).decode (C.readCopy n t i) word = some copy ∧ copy.verify (C.primitives n) = true ∧
      ∀ j : Fin (C.count n), (C.pair n j).1 = (C.pair n i).1 →
        ∃ other alt, C.copyWitness n w j = some other ∧
          (C.selectedCode n j).decode (C.readCopy n t j) other = some alt ∧ alt.bit = copy.bit := by
  obtain ⟨word,copy,parsed,decoded,valid,_,same⟩ := C.verified_copy_share n normal t b w ok i
  exact ⟨word,copy,parsed,decoded,valid,same⟩

private theorem copyIndex_append (i : Fin (C.count n)) (t u : Transcript)
    (ht : t.length = i.val * C.span n) (hu : u.length < C.span n) :
    (t ++ u).length / C.span n = i.val := by
  rw [List.length_append, ht, Nat.mul_comm i.val,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]

private theorem readCopy_append (i : Fin (C.count n)) (t u : Transcript)
    (ht : t.length = i.val * C.span n) (hu : u.length ≤ C.span n) :
    C.readCopy n (t ++ u) i = u := by
  unfold readCopy
  rw [← ht, List.drop_append, Nat.sub_self]
  simp only [List.drop_length, List.drop_zero, List.nil_append]
  exact List.take_of_length_le hu

theorem send_at_copy (normal : C.normal n = true) (b : Bool) (s : Bits (C.senderCoins n))
    (i : Fin (C.count n)) (t u : Transcript)
    (ht : t.length = i.val * C.span n) (hu : u.length < C.span n) :
    C.protocol.send n b s (t ++ u) =
      (C.selectedCode n i).send (C.share n b s i) (C.senderTape n s i) u := by
  simp only [protocol, normal, ite_true, sendCopy, C.copyIndex_append n i t u ht hu,
    dite_eq_left i.isLt, C.readCopy_append n i t u ht hu.le]

theorem reply_at_copy (normal : C.normal n = true) (r : Bits (C.receiverCoins n))
    (i : Fin (C.count n)) (t u : Transcript)
    (ht : t.length = i.val * C.span n) (hu : u.length < C.span n) (m : Message) :
    C.protocol.reply n r (t ++ u) m =
      (C.selectedCode n i).reply (C.receiverTape n r i) u m := by
  simp only [protocol, normal, ite_true, replyCopy, C.copyIndex_append n i t u ht hu,
    dite_eq_left i.isLt, C.readCopy_append n i t u ht hu.le]

private def globalStep (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n))
    (t : Transcript) : Transcript :=
  let m := C.sendCopy n b s t
  t ++ [(m, C.replyCopy n r t m)]

private def localStep (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n))
    (i : Fin (C.count n)) : Transcript → Transcript :=
  (C.selectedCode n i).step (C.share n b s i) (C.senderTape n s i) (C.receiverTape n r i)

def block (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n))
    (i : Fin (C.count n)) : Transcript :=
  (C.localStep n b s r i)^[C.span n] []

def completed (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n)) :
    ℕ → Transcript :=
  Nat.rec [] (fun i t => t ++ if h : i < C.count n then C.block n b s r ⟨i,h⟩ else [])

theorem completed_succ (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n))
    (i : Fin (C.count n)) :
    C.completed n b s r (i.val + 1) = C.completed n b s r i.val ++ C.block n b s r i := by
  change _ ++ (if h : i.val < C.count n then C.block n b s r ⟨i.val,h⟩ else []) = _
  rw [dite_eq_left i.isLt]
  rfl

section HonestTranscript

variable (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n))

private theorem block_length (i : Fin (C.count n)) : (C.block n b s r i).length = C.span n :=
  (C.selectedCode n i).prefix_length _ _ _ _

private theorem prefix_length (i : ℕ) (hi : i ≤ C.count n) :
    (C.completed n b s r i).length = i * C.span n := by
  induction i with
  | zero => simp [completed]
  | succ i ih =>
    have hlt : i < C.count n := by omega
    rw [C.completed_succ n b s r ⟨i, hlt⟩, List.length_append, ih hlt.le, C.block_length,
      Nat.add_mul, one_mul]

private theorem local_iterate (i : Fin (C.count n)) (k : ℕ) (hk : k ≤ C.span n) :
    (C.globalStep n b s r)^[k] (C.completed n b s r i.val) =
      C.completed n b s r i.val ++ (C.localStep n b s r i)^[k] [] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    let t := (C.localStep n b s r i)^[k] []
    let p := C.completed n b s r i.val
    have ht : t.length = k := (C.selectedCode n i).prefix_length _ _ _ _
    have hp : p.length = i.val * C.span n := C.prefix_length n b s r _ i.isLt.le
    have hh := C.copyIndex_append n i p t hp (by omega)
    have hd := C.readCopy_append n i p t hp (by omega)
    change C.globalStep n b s r (p ++ t) = p ++ C.localStep n b s r i t
    simp only [globalStep, sendCopy, replyCopy, hh, dite_eq_left i.isLt, hd,
      localStep, CopyCode.step, List.append_assoc]

private theorem global_iterate (i : ℕ) (hi : i ≤ C.count n) :
    (C.globalStep n b s r)^[i * C.span n] [] = C.completed n b s r i := by
  induction i with
  | zero => simp [completed]
  | succ i ih =>
    have hlt : i < C.count n := by omega
    rw [Nat.add_mul, one_mul, Nat.add_comm (i * C.span n),
      Function.iterate_add_apply, ih hlt.le]
    rw [C.local_iterate n b s r ⟨i, hlt⟩ _ le_rfl]
    exact (C.completed_succ n b s r ⟨i,hlt⟩).symm

private theorem prefix_readCopy (i : Fin (C.count n)) (j : ℕ) (hj : i.val < j)
    (hc : j ≤ C.count n) :
    C.readCopy n (C.completed n b s r j) i = C.block n b s r i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjc : j < C.count n := by omega
    rw [C.completed_succ n b s r ⟨j,hjc⟩]
    by_cases he : i.val = j
    · subst j
      unfold readCopy
      rw [← C.prefix_length n b s r i.val i.isLt.le, List.drop_append, Nat.sub_self]
      simp only [List.drop_length, List.drop_zero, List.nil_append]
      exact List.take_of_length_le (by rw [C.block_length])
    · have hlt : i.val < j := by omega
      have hlen := C.prefix_length n b s r j (by omega)
      have hfit : i.val * C.span n + C.span n ≤ (C.completed n b s r j).length := calc
        _ = (i.val + 1) * C.span n := by rw [Nat.add_mul, one_mul]
        _ ≤ j * C.span n := Nat.mul_le_mul_right _ (by omega)
        _ = _ := hlen.symm
      have hd : i.val * C.span n ≤ (C.completed n b s r j).length := by omega
      have ht : C.span n ≤ ((C.completed n b s r j).drop (i.val * C.span n)).length := by
        rw [List.length_drop]
        omega
      unfold readCopy at *
      rw [List.drop_append, Nat.sub_eq_zero_of_le hd, List.drop_zero,
        List.take_append_of_le_length ht]
      exact ih hlt (by omega)

theorem honest_normal (h : C.normal n = true) :
    C.protocol.honestTranscript n b s r = C.completed n b s r (C.count n) := by
  simp only [BitProtocol.honestTranscript, protocol, h, ite_true]
  exact C.global_iterate n b s r (C.count n) le_rfl

/-- Public length of the concatenation of the completed native copies. -/
theorem completed_length (i : ℕ) (hi : i ≤ C.count n) :
    (C.completed n b s r i).length = i * C.span n :=
  C.prefix_length n b s r i hi

end HonestTranscript

private def honestBlock (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n))
    (i : Fin (C.count n)) : HonestCopy (C.primitives n) (C.inputPred n) :=
  (C.selectedCode n i).honest (C.share n b s i) (C.senderTape n s i) (C.receiverTape n r i)

private def honestShared (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n)) :
    HonestRun (C.primitives n) (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) true :=
  .shared (C.other n s) (fun i j => C.honestBlock n b s r ((C.pair n).symm (i, j)))

private theorem decodeCopies_honest (b : Bool) (s : Bits (C.senderCoins n))
    (r : Bits (C.receiverCoins n)) :
    let t := C.completed n b s r (C.count n)
    C.decodeCopies n t (C.revealCopies n b s t) = some ((C.honestShared n b s r).opening b) := by
  let t := C.completed n b s r (C.count n)
  let words (i : Fin (C.count n)) :=
    (C.selectedCode n i).reveal (C.share n b s i) (C.senderTape n s i) (C.readCopy n t i)
  let decoded (i : Fin (C.count n)) := (C.selectedCode n i).decode (C.readCopy n t i) (words i)
  have hlen : t.length = C.count n * C.span n := C.prefix_length n b s r _ le_rfl
  have hp :
      GraphWire.parseVector GraphWire.parseFrame (C.count n) (C.revealCopies n b s t) =
        some (words, []) := by
    change GraphWire.parseVector GraphWire.parseFrame (C.count n)
      (GraphWire.encodeVector GraphWire.frame words) = _
    simpa only [List.append_nil] using GraphWire.parseVector_append GraphWire.frame
      GraphWire.parseFrame GraphWire.parseFrame_append words []
  have hd (i : Fin (C.count n)) :
      decoded i = some ((C.honestBlock n b s r i).opening (C.share n b s i)) := by
    unfold decoded words t
    rw [C.prefix_readCopy n b s r i _ i.isLt le_rfl]
    exact (C.selectedCode n i).decodeHonest _ _ _
  have hh : ∀ i, (decoded i).isSome = true := fun i => by rw [hd]; rfl
  change C.decodeCopies n t (C.revealCopies n b s t) = _
  unfold decodeCopies
  rw [ite_eq_right (not_not_intro hlen), hp]
  let copies (i j) := (decoded ((C.pair n).symm (i, j))).get (hh ((C.pair n).symm (i, j)))
  have hcopies (i j) : copies i j =
      (C.honestBlock n b s r ((C.pair n).symm (i, j))).opening
        (honestShares b (C.other n s) i) := by
    let k := (C.pair n).symm (i, j)
    have hk : C.share n b s k = honestShares b (C.other n s) i := by
      simp [k, share]
    unfold copies
    change (decoded k).get _ = _
    rw [← hk]
    exact Option.get_of_eq_some (hh k) (hd k)
  have hshares (i) : (copies i 0).bit = honestShares b (C.other n s) i := by
    rw [hcopies]
    exact ((C.honestBlock n b s r _).agrees _).1
  change (if h : ∀ i, (decoded i).isSome = true then
    some (Opening.shared
      (fun i => ((decoded ((C.pair n).symm (i,0))).get (h ((C.pair n).symm (i,0)))).bit)
      (fun i j => (decoded ((C.pair n).symm (i,j))).get (h ((C.pair n).symm (i,j)))))
    else none) = _
  rw [dite_eq_left hh]
  congr 1
  exact congrArg₂ Opening.shared (funext hshares) (funext fun i => funext (hcopies i))

private def honestAt (normal : Bool) (b : Bool) (s : Bits (C.senderCoins n))
    (r : Bits (C.receiverCoins n)) :
    HonestRun (C.primitives n) (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) normal := by
  cases normal
  · exact .direct
  · exact C.honestShared n b s r

private def honest (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n)) :
    HonestRun (C.primitives n) (C.inputPred n) (C.componentsPred n) (C.repetitionsPred n) (C.normal n) :=
  C.honestAt n (C.normal n) b s r

private theorem decode_honest (b : Bool) (s : Bits (C.senderCoins n)) (r : Bits (C.receiverCoins n)) :
    let t := C.protocol.honestTranscript n b s r
    C.decode n t (C.protocol.openBit n b s t) = some ((C.honest n b s r).opening b) := by
  simp only [decode, honest]
  generalize hh : C.normal n = normal
  cases normal
  · simp [decodeAt, honestAt, hh, BitProtocol.honestTranscript, protocol, decodeDirect,
      HonestRun.opening]
  · rw [C.honest_normal n b s r hh]
    simpa [decodeAt, honestAt, hh, protocol] using C.decodeCopies_honest n b s r

/-- The protocol decoder and honest transcript need no global wire-law
assumption once each local copy has its own verified serialization. -/
def honestOpening : HonestOpeningRealization C.protocol where
  primitives := C.primitives
  normal := C.normal
  inputPred := C.inputPred
  componentsPred := C.componentsPred
  repetitionsPred := C.repetitionsPred
  decode := C.decode
  honest := C.honest
  verifyWire := fun _ _ _ _ => rfl
  decodeHonest := C.decode_honest

theorem perfectlyCorrect : PerfectlyCorrect C.protocol :=
  C.honestOpening.perfectlyCorrect

end Copies
end OwfCommit.SharedCommitment
