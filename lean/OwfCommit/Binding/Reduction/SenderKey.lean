import OwfCommit.Binding.NativeSenderOpening
import OwfCommit.Hashing.KeyInjection

/-! A parsed header of a reached opening contains the receiver's selected
tape key. This includes encodings of width zero. -/
namespace OwfCommit.SenderKey
open NativeSenderOpening TwoPhaseCommitment SharedCommitment KeyInjection
open scoped Classical
noncomputable section

/-- Public receiver messages agree with the same fixed tape throughout the
transcript. A local measurement on the sender's workspace preserves this property. -/
def Answered (P : BitProtocol) (n : ℕ) (tape : Bits (P.receiverCoins n)) (t : Transcript) : Prop :=
  ∀ k (inside : k < t.length), t[k].2 = P.reply n tape (t.take k) t[k].1

theorem Answered.exchange {P : BitProtocol} {n : ℕ} {tape : Bits (P.receiverCoins n)} {t : Transcript}
    (ok : Answered P n tape t) (m : Message) : Answered P n tape (t ++ [(m,P.reply n tape t m)]) := by
  intro k inside
  by_cases old : k < t.length
  · simpa only [List.getElem_append_left old,List.take_append_of_le_length old.le] using ok k old
  · simp only [List.length_append,List.length_cons,List.length_nil] at inside
    have same : k = t.length := by omega
    subst k
    simp [List.getElem_append_right le_rfl,List.take_append_of_le_length le_rfl]

theorem answered_advance (C : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
    (k : ℕ) {p q : Position C P n} (ok : Answered P n p.tape p.transcript)
    (step : some q ∈ ((process C P n live).advance k (some p)).support) :
    q.tape = p.tape ∧ Answered P n q.tape q.transcript := by
  obtain ⟨o,_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp step
  rcases o with _ | ⟨m,c,ρ⟩
  · cases h
  · by_cases good : live (NativeSenderOpening.exchange C P n p m) = true
    · have eq : (⟨p.tape,NativeSenderOpening.exchange C P n p m,c,ρ⟩ : Position C P n) = q :=
        Option.some.inj (by simpa only [reply,good,ite_true] using h)
      subst q
      exact ⟨rfl,ok.exchange m⟩
    · simp [reply,good] at h

theorem receiver_reply (C : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
    {j : ℕ} {p : Position C P n} (reached : Reached C P n live j p) :
    ∀ k (inside : k < p.transcript.length), p.transcript[k].2 =
      P.reply n p.tape (p.transcript.take k) p.transcript[k].1 := by
  induction reached with
  | start r => simp [start]
  | @next j p q _ i _ row ih =>
    generalize report C P n p j i = res at row
    rcases res with _ | ⟨m,c,ρ⟩
    · cases row
    · by_cases valid : live (exchange C P n p m) = true
      · have eq : (⟨p.tape,exchange C P n p m,c,ρ⟩ : Position C P n) = q :=
          Option.some.inj (by simpa only [reply,valid,ite_true] using row)
        subst q
        intro k inside
        change k < (p.transcript ++ [_]).length at inside
        change (p.transcript ++ [_])[k].2 = P.reply n p.tape ((p.transcript ++ [_]).take k) (p.transcript ++ [_])[k].1
        by_cases old : k < p.transcript.length
        · simpa only [List.getElem_append_left old,List.take_append_of_le_length old.le] using ih k old
        · simp only [List.length_append,List.length_cons,List.length_nil] at inside
          have same : k = p.transcript.length := by omega
          subst k
          simp [List.getElem_append_right le_rfl,List.take_append_of_le_length le_rfl]
      · simp [reply,valid] at row

private theorem header_packet {H : HonestOpening.Primitives} {input r₁ : ℕ} (S : CopySetup H input)
    {t : Transcript} {head : CopySetup.Header input S.keyWidth}
    (parsed : S.parseHeader (r₁ := r₁) t = some head) :
    t[r₁]? = some (List.ofFn head.mask,List.ofFn head.key) := by
  unfold CopySetup.parseHeader at parsed
  split at parsed
  · rename_i m k y b tail eq
    cases hm : InteractiveHashing.decodeBits (input+1) m with
    | none => simp [hm] at parsed
    | some mask =>
      cases hk : InteractiveHashing.decodeBits S.keyWidth k with
      | none => simp [hm,hk] at parsed
      | some key =>
        by_cases h : y.length = S.outputWidth
        · simp [hm,hk,h] at parsed
          subst head
          rw [← Nat.add_zero r₁,← List.getElem?_drop (xs := t) (i := r₁)]
          simp [eq,CopySetup.decodeBits_word hm,CopySetup.decodeBits_word hk]
        · simp [hm,hk,h] at parsed
  · contradiction

theorem header_key_of_replies (C : Circuit) (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n)) (R : PublicStop.Rule)
    (normal : A.normal n = true) {p : Position C (R.protocol A.copies.protocol) n}
    (answered : Answered (R.protocol A.copies.protocol) n p.tape p.transcript)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) = some head) :
    head.key = (A.setup n).key (A.copies.receiverTape n p.tape i) := by
  let off := i.val * A.copies.span n
  let f := A.firstRounds n
  have fit : f < A.copies.span n := by change A.firstRounds n < A.firstRounds n + 3 + A.secondRounds n + 1; omega
  have packet := header_packet (A.setup n) parsed
  change ((p.transcript.drop off).take (A.copies.span n))[f]? = _ at packet
  rw [List.getElem?_take,ite_eq_left fit,List.getElem?_drop] at packet
  obtain ⟨inside,elem⟩ := List.getElem?_eq_some_iff.mp packet
  have honest := answered (off+f) inside
  rw [elem,List.take_add] at honest
  let first := p.transcript.take off
  let localPart := (p.transcript.drop off).take f
  have lo : first.length = off := by simp [first,Nat.min_eq_left (show off ≤ p.transcript.length by omega)]
  have localLen : localPart.length = f := by simp [localPart,Nat.min_eq_left (show f ≤ p.transcript.length - off by omega)]
  let pair := layout A n i p.tape
  have replace : inject A n i pair.1 pair.2 = p.tape := (layout A n i).symm_apply_apply _
  have emitted := at_key A n i R normal pair.1 pair.2 first localPart lo localLen (List.ofFn head.mask)
  rw [replace] at emitted
  change List.ofFn head.key = (R.protocol A.copies.protocol).reply n p.tape (first++localPart) (List.ofFn head.mask) at honest
  rw [emitted] at honest
  split at honest
  · exact List.ofFn_inj.mp honest
  · have empty := congrArg List.length honest
    simp only [List.length_ofFn,List.length_nil] at empty
    funext u
    have := u.isLt
    omega

theorem header_key (C : Circuit) (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n)) (R : PublicStop.Rule)
    (normal : A.normal n = true) {j : ℕ} {p : Position C (R.protocol A.copies.protocol) n}
    (reached : Reached C (R.protocol A.copies.protocol) n (R.valid n) j p)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) = some head) :
    head.key = (A.setup n).key (A.copies.receiverTape n p.tape i) :=
  header_key_of_replies C A n i R normal (receiver_reply C _ n _ reached) parsed

end
end OwfCommit.SenderKey
