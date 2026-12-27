import OwfCommit.Trees.NativeSubtreeHiding

/-! Deterministic decoding of a scheduled run against a fixed public wire. -/
namespace OwfCommit.ScheduleRead
open InterleavedHiding NativeHonestTree NativeSubtreeHiding ClassicalInteraction
open scoped Classical BigOperators
noncomputable section

variable {I X Y : Type} [DecidableEq I] {bound : ℕ}
private abbrev M := WireWord bound
variable {s : I → Protocol X Y (M (bound := bound))}

def read : {s : I → Protocol X Y (WireWord bound)} →
    Scheduled s → (I → X) → Transcript → Option (I → Y)
  | _, .abort _, _, _ => none
  | _, .done out, x, [] => some (fun i => out i (x i))
  | _, .done _, _, _::_ => none
  | _, .exchange _ _ _ _ _ _, _, [] => none
  | _, .exchange _ i msg _ _ next, x, (word,reply)::rest =>
    let a := msg (x i)
    if WireWord.wire a = word ∧ reply.length ≤ bound then read (next a (WireWord.encode bound reply)) x rest
    else none

variable {messages : Finset Message} (Q : ReplyPolicy messages)

private theorem outside (P : Scheduled s) (x : I → X) (pre : Transcript) (F : Transcript → (I → Y) → ℝ)
    (zero : ∀ tail z, F (pre ++ tail) z = 0) :
    P.replay (ReplyTable.ofPolicy Q WireWord.wire) x F pre = 0 := by
  induction P generalizing pre with
  | abort => rfl
  | done out => simpa [Scheduled.replay] using zero [] (fun i => out i (x i))
  | exchange _ i msg _ _ next ih =>
    apply Finset.sum_eq_zero
    intro b _
    rw [ih]
    · exact mul_zero _
    · intro tail z
      simpa [ReplyTable.advance, ReplyTable.ofPolicy, List.append_assoc] using
        zero ([(WireWord.wire (msg (x i)),WireWord.wire b)] ++ tail) z

private theorem misses (P : Scheduled s) (x : I → X) (pre : Transcript) (packet : Message × Message)
    (w : Transcript) (F : (I → Y) → ℝ) (ne : ∀ tail : Transcript, packet::tail ≠ w) :
    P.replay (ReplyTable.ofPolicy Q WireWord.wire) x (fun seen z => if seen = pre ++ w then F z else 0)
      (pre ++ [packet]) = 0 :=
  outside Q P x _ _ fun tail _ => by
    apply ite_eq_right
    intro e
    apply ne tail
    exact List.append_cancel_left (by simpa only [List.append_assoc, List.singleton_append] using e)

theorem replay_wire (P : Scheduled s) (x : I → X) (pre w : Transcript) (F : (I → Y) → ℝ) :
    P.replay (ReplyTable.ofPolicy Q WireWord.wire) x (fun seen z => if seen = pre ++ w then F z else 0) pre =
      wireMass Q pre w * (read P x w).elim 0 F := by
  induction P generalizing pre w with
  | abort => simp [Scheduled.replay, read]
  | done out => cases w <;> simp [Scheduled.replay, read, wireMass]
  | exchange _ i msg _ _ next ih =>
    let a := msg (x i)
    cases w with
    | nil =>
      simp only [read, wireMass, Option.elim, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      apply mul_eq_zero_of_right
      exact misses Q (next a b) x pre _ [] F (by simp)
    | cons head rest =>
      obtain ⟨word,reply⟩ := head
      let b := WireWord.encode bound reply
      have miss (c : WireWord bound) (ne : (WireWord.wire a,WireWord.wire c) ≠ (word,reply)) :
          (next a c).replay (ReplyTable.ofPolicy Q WireWord.wire) x
            (fun seen z => if seen = pre ++ (word,reply)::rest then F z else 0)
            ((ReplyTable.ofPolicy Q WireWord.wire).advance pre a c) = 0 :=
        misses Q _ x pre _ _ F (fun _ e => ne (List.cons.inj e).1)
      by_cases ok : WireWord.wire a = word ∧ reply.length ≤ bound
      · have eb : WireWord.wire b = reply := WireWord.wire_encode _ ok.2
        unfold Scheduled.replay
        rw [Finset.sum_eq_single b]
        · have target : pre ++ (word,reply)::rest =
              ((ReplyTable.ofPolicy Q WireWord.wire).advance pre a b) ++ rest := by
            simp [ReplyTable.advance, ReplyTable.ofPolicy, ok.1, eb]
          rw [target, ih]
          simp only [read, show msg (x i) = a from rfl, ok]
          change replyMass Q pre (WireWord.wire a) (WireWord.wire b) *
            (wireMass Q (pre ++ [(WireWord.wire a,WireWord.wire b)]) rest * _) =
            (replyMass Q pre word reply * wireMass Q (pre ++ [(word,reply)]) rest) * _
          rw [ok.1, eb, mul_assoc]
          simp [b]
        · intro c _ different
          apply mul_eq_zero_of_right
          apply miss c
          intro eq
          exact different (WireWord.wire.injective ((congrArg Prod.snd eq).trans eb.symm))
        · simp
      · simp only [read, show msg (x i) = a from rfl, ite_eq_right ok, Option.elim, mul_zero]
        apply Finset.sum_eq_zero
        intro c _
        apply mul_eq_zero_of_right
        apply miss c
        intro eq
        apply ok
        refine ⟨congrArg Prod.fst eq, ?_⟩
        have eqr : WireWord.wire c = reply := congrArg Prod.snd eq
        rw [← eqr]
        change (List.ofFn c.2).length ≤ bound
        rw [List.length_ofFn]
        exact Nat.le_of_lt_succ c.1.isLt

end
end OwfCommit.ScheduleRead
