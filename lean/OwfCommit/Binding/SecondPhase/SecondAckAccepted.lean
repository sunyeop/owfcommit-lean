import OwfCommit.Binding.SecondPhase.SecondAckPrefix
import OwfCommit.Binding.SecondPhase.SecondJobReplies
import OwfCommit.Recording.Coverage.MarkedHeader

/-! Surviving the actual forced branch-two first ACK supplies the checked
first opening used by the second-phase receiver. -/
namespace OwfCommit.SecondAckAccepted

open NativeSenderOpening ProverInstruments TwoPhaseCommitment
open KeyInjection BranchExecution PublicHashKey UnreadCoins
open PrivateStopping OrderedArrival ResampledTrial
open scoped Classical
open private OwfCommit.ExchangeGrammar.next_copy OwfCommit.ExchangeGrammar.localNext OwfCommit.ExchangeGrammar.next from OwfCommit.Trees.ExchangeGrammar
open private OwfCommit.MarkedHeader.header_packet from OwfCommit.Recording.Coverage.MarkedHeader
open private OwfCommit.SecondAckPrefix.afterDigest OwfCommit.SecondAckPrefix.sendFirstOpening
  from OwfCommit.Binding.SecondPhase.SecondAckPrefix
noncomputable section

private theorem accepted_exchange {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
    {t : Transcript} {e : Emission D} {r : Message} {q : Row D}
    (live : answer D n R t e r = some q) :
    q.transcript = t ++ [(e.digest,r)] ∧ R.valid n (t ++ [(e.digest,r)]) = true := by
  dsimp only [answer] at live
  split at live
  · rename_i good
    cases live
    exact ⟨rfl,good⟩
  · contradiction

private theorem append_ack {H input a b s r : _} (S : CopySetup H input) (T : TreeCode H input a b s r)
    (t : Transcript) (m : Message) (atAck : t.length = a+2)
    (branch : (t[a+1]?).map Prod.snd = some [true])
    (checked : ((S.parseHeader (r₁ := a) t).bind fun head => S.checkedFirst T t head m).isSome = true) :
    (S.recordedFirst T (t ++ [(m,[true])])).isSome = true := by
  cases parsed : S.parseHeader (r₁ := a) t with
  | none => simp [parsed] at checked
  | some head =>
    have packet := OwfCommit.MarkedHeader.header_packet S parsed
    rw [packet] at branch
    have second : head.second = true := by simpa using branch
    have drop_len : (t.drop a).length = 2 := by simp [atAck]
    obtain ⟨first,digest,dropped⟩ := List.length_eq_two.mp drop_len
    have post : (t ++ [(m,[true])]).drop a = [first,digest,(m,[true])] := by
      rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero,dropped]
      rfl
    have header : S.parseHeader (r₁ := a) (t ++ [(m,[true])]) = some head := by
      unfold CopySetup.parseHeader at parsed ⊢
      rw [dropped] at parsed
      rw [post]
      rcases first with ⟨mask,key⟩
      rcases digest with ⟨hash,bits⟩
      cases bits with
      | nil => cases parsed
      | cons bit rest =>
        cases rest with
        | nil => exact parsed
        | cons => cases parsed
    have firstWire : CopySetup.firstPart (r₁ := a) (t ++ [(m,[true])]) =
        CopySetup.firstPart (r₁ := a) t := by
      exact List.take_append_of_le_length (by omega)
    have same : S.checkedFirst T (t ++ [(m,[true])]) head m = S.checkedFirst T t head m := by
      simp only [CopySetup.checkedFirst,firstWire]
    simpa [CopySetup.recordedFirst,header,second,post,same,parsed] using checked

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev R := ExchangeGrammar.rule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
private abbrev cut := PreKeyExecution.boundary (A I f) n i
private abbrev atDigest := answerAt (A I f) n i
private abbrev off := i.val*(A I f).copies.span n

include normal in
private theorem live_ack {t : Transcript} {m ack : Message}
    (clock : t.length = off I f n i + (A I f).firstRounds n + 2)
    (branch : (t[atDigest I f n i]?).map Prod.snd = some [true])
    (valid : (R I f).valid n (t ++ [(m,ack)]) = true) :
    SecondJobReplies.acknowledged I.wire f n i (t ++ [(m,ack)]) = true := by
  let T := A I f
  let pre := t.take (off I f n i)
  let loc := t.drop (off I f n i)
  let pair := T.copies.pair n i
  change t.length = off I f n i + T.firstRounds n + 2 at clock
  have h := (ProtocolGrid.normal_iff I.wire f n).mp normal
  let fmt := ExchangeGrammar.copyFormat (ExchangeGrammar.shapeAt I.wire f n h pair.1) (T.setup n)
  have atAck : loc.length = T.firstRounds n+2 := by
    change (t.drop (off I f n i)).length = _
    rw [List.length_drop,clock]
    omega
  have before : pre.length = off I f n i := by
    exact List.length_take.trans (Nat.min_eq_left (by omega))
  have split : pre ++ loc = t := List.take_append_drop _ _
  have room : loc.length+1 ≤ T.copies.span n := by
    change loc.length+1 ≤ T.firstRounds n+3+T.secondRounds n+1
    omega
  have grammar : fmt.firstRounds = T.firstRounds n := (ExchangeGrammar.grammarAt I.wire f n h pair.1 pair.2).1.1
  have chosen : (loc[T.firstRounds n+1]?).map Prod.snd = some [true] := by
    change (((t.drop (off I f n i))[T.firstRounds n+1]?).map Prod.snd) = _
    rw [List.getElem?_drop]
    exact branch
  have branchChoice : fmt.choseSecond loc = true := by
    unfold ExchangeGrammar.CopyFormat.choseSecond
    rw [grammar,chosen]
    rfl
  rw [PublicStop.Rule.valid_snoc] at valid
  have sendOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  have ackOK := (Bool.and_eq_true_iff.mp valid).2
  have rule := OwfCommit.ExchangeGrammar.next_copy I.wire f n h i pre loc before (by omega : loc.length < T.copies.span n)
  rw [split] at rule
  change (OwfCommit.ExchangeGrammar.next I.wire f n t).senderOK m = true at sendOK
  change (OwfCommit.ExchangeGrammar.next I.wire f n t).replyOK ack = true at ackOK
  rw [rule] at sendOK ackOK
  change ((fmt.next loc).senderOK m && ExchangeGrammar.openingGate (T.tree n pair.1 pair.2) (T.setup n) loc m) = true at sendOK
  change (fmt.next loc).replyOK ack = true at ackOK
  have ackSlot : loc.length = fmt.openerPrefix.length := by rw [ExchangeGrammar.CopyFormat.openerPrefix_length,grammar,atAck]
  unfold ExchangeGrammar.CopyFormat.next ExchangeGrammar.atExchange ExchangeGrammar.CopyFormat.rules at ackOK
  rw [branchChoice, List.getElem?_append_right ackSlot.ge,ackSlot,Nat.sub_self] at ackOK
  have ackTrue : ack = [true] := by
    simpa [ExchangeGrammar.CopyFormat.remaining] using ackOK
  have gate := (Bool.and_eq_true_iff.mp sendOK).2
  have checked : (((T.setup n).parseHeader (r₁ := T.firstRounds n) loc).bind
      fun head => (T.setup n).checkedFirst (T.tree n pair.1 pair.2) loc head m).isSome = true := by
    simpa only [ExchangeGrammar.openingGate,atAck,chosen, and_self,ite_true] using gate
  unfold SecondJobReplies.acknowledged
  have copy : T.copies.readCopy n (t ++ [(m,ack)]) i = loc ++ [(m,ack)] := by
    change (((t ++ [(m,ack)]).drop (off I f n i)).take (T.copies.span n)) = loc ++ [(m,ack)]
    have offset : off I f n i ≤ t.length := by omega
    rw [List.drop_append,Nat.sub_eq_zero_of_le offset,List.drop_zero]
    apply List.take_of_length_le
    rw [List.length_append]
    exact room
  rw [copy,ackTrue]
  exact append_ack (T.setup n) (T.tree n pair.1 pair.2) loc m atAck chosen checked

omit normal in
private theorem delivered_branch {tape : Tape (A I f) n} {t : Transcript} {m : Message}
    (normal : (A I f).normal n = true)
    (clock : t.length = atDigest I f n i)
    (forced : ((A I f).setup n).branch ((A I f).copies.receiverTape n tape i) = true)
    (valid : (R I f).valid n (t ++ [(m,wire (A I f) n (R I f) tape t m)]) = true) :
    wire (A I f) n (R I f) tape t m = [true] := by
  let pre := t.take (off I f n i)
  let loc := t.drop (off I f n i)
  change t.length = off I f n i + (A I f).firstRounds n+1 at clock
  have len : pre.length = off I f n i := List.length_take.trans (Nat.min_eq_left (by omega))
  have slot : loc.length = (A I f).firstRounds n+1 := by
    change (t.drop (off I f n i)).length = _
    rw [List.length_drop,clock]
    omega
  have together : pre ++ loc = t := List.take_append_drop _ _
  have reply := reply_at_answer (A I f) n i (R I f) normal tape pre loc len slot m
  rw [together,forced] at reply
  change wire (A I f) n (R I f) tape t m = _ at reply
  split at reply
  · exact reply
  · rw [reply,ExchangeGrammar.reject_empty_branch_reply I.wire f n normal i t clock m] at valid
    contradiction

include normal in
/-- Every live ACK row after a forced branch two has a successfully
recorded first opening. The saved row needs only the mask clock: all
packet and opening checks are supplied by the continuation itself. -/
theorem acknowledged_of_forced {tape : Tape (A I f) n} {saved : Option (Saved D)} {q : Row D}
    (atClock : ∀ m, saved = some m → m.transcript.length = cut I f n i)
    (forced : ((A I f).setup n).branch ((A I f).copies.receiverTape n tape i) = true)
    (live : some q ∈ (SecondAckPrefix.acknowledge I f D (R I f) n i tape saved).support) :
    SecondJobReplies.acknowledged I.wire f n i q.transcript = true := by
  unfold SecondAckPrefix.acknowledge at live
  obtain ⟨o,previous,finish⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  cases o with
  | none => simp [OwfCommit.SecondAckPrefix.sendFirstOpening] at finish
  | some p =>
    unfold OwfCommit.SecondAckPrefix.afterDigest at previous
    cases ready : complete D (A I f) n (R I f) tape saved with
    | none => simp [ready] at previous
    | some before =>
      rw [ready] at previous
      cases saved with
      | none => cases ready
      | some mask =>
        obtain ⟨eqMask,_⟩ := accepted_exchange D (R I f) n ready
        have maskClock := atClock mask rfl
        have digestClock : before.transcript.length = atDigest I f n i := by
          rw [eqMask,List.length_append]
          simp only [List.length_cons,List.length_nil,Nat.zero_add,maskClock]
          rfl
        obtain ⟨out,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp previous
        cases out with
        | none => cases same
        | some digest =>
          let br := wire (A I f) n (R I f) tape before.transcript digest.digest
          obtain ⟨eqDigest,digestValid⟩ := accepted_exchange D (R I f) n
            (show answer D n (R I f) before.transcript digest br = some p from same)
          have branchTrue : br = [true] := delivered_branch I f n i normal digestClock forced digestValid
          unfold OwfCommit.SecondAckPrefix.sendFirstOpening at finish
          obtain ⟨packet,_,answered⟩ := (PMF.mem_support_map_iff _ _ _).mp finish
          rcases packet with _ | ⟨word,control,ρ⟩
          · cases answered
          · let ack := wire (A I f) n (R I f) tape p.transcript word
            obtain ⟨eqAck,ackValid⟩ := accepted_exchange D (R I f) n
              (show answer D n (R I f) p.transcript ⟨word,control,ρ,p.memory⟩ ack = some q from answered)
            rw [eqAck]
            apply live_ack I f n i normal _ _ ackValid
            · rw [eqDigest,List.length_append,digestClock]
              rfl
            · rw [eqDigest,← digestClock,List.getElem?_append_right le_rfl,Nat.sub_self,branchTrue]
              rfl

end
end OwfCommit.SecondAckAccepted
