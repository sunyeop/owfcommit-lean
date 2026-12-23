import ClassicalMessageTheorem

/-! A public abort in a fixed-round transcript. The first offending
exchange remains visible. Later honest messages are empty and every
opening of the stopped transcript is rejected. -/
namespace OwfCommit.PublicStop
open Matrix
open scoped ComplexOrder

structure Rule where
  senderOK : ℕ → Transcript → Message → Bool
  replyOK : ℕ → Transcript → Message → Message → Bool

namespace Rule
variable (R : Rule)

def scan (R : Rule) (n : ℕ) : Transcript → Transcript → Bool
  | _, [] => true
  | history, (m,r)::rest => R.senderOK n history m && R.replyOK n history m r &&
      scan R n (history++[(m,r)]) rest

def valid (n : ℕ) (t : Transcript) : Bool := R.scan n [] t

theorem scan_append (n : ℕ) (history x y : Transcript) :
    R.scan n history (x++y) = (R.scan n history x && R.scan n (history++x) y) := by
  induction x generalizing history with
  | nil => simp [scan]
  | cons e xs ih =>
    obtain ⟨m,r⟩ := e
    simp only [List.cons_append,scan,ih,List.append_assoc,List.nil_append,Bool.and_assoc]

theorem valid_append (n : ℕ) (x y : Transcript) :
    R.valid n (x++y) = (R.valid n x && R.scan n x y) := by
  simpa only [valid,List.nil_append] using R.scan_append n [] x y

theorem valid_snoc (n : ℕ) (t : Transcript) (m r : Message) :
    R.valid n (t++[(m,r)]) = (R.valid n t && R.senderOK n t m && R.replyOK n t m r) := by
  simp [valid_append,scan,Bool.and_assoc]

def protocol (P : BitProtocol) : BitProtocol where
  rounds := P.rounds
  senderCoins := P.senderCoins
  receiverCoins := P.receiverCoins
  send n b s t := if R.valid n t then P.send n b s t else []
  reply n r t m := if R.valid n t && R.senderOK n t m then P.reply n r t m else []
  openBit n b s t := if R.valid n t then P.openBit n b s t else []
  verify n t b w := R.valid n t && P.verify n t b w

inductive Observation
  | complete (history : Transcript)
  | invalidSender (history : Transcript) (message : Message)
  | invalidReply (history : Transcript) (message reply : Message)
  deriving DecidableEq

/-- Erase clock padding and retain the first offending public word. A
receiver answer after an already malformed sender word is never exposed. -/
def observeFrom (R : Rule) (n : ℕ) : Transcript → Transcript → Observation
  | h, [] => .complete h
  | h, (m,r)::tail =>
    if R.senderOK n h m then
      if R.replyOK n h m r then observeFrom R n (h++[(m,r)]) tail
      else .invalidReply h m r
    else .invalidSender h m

def observe (n : ℕ) (t : Transcript) := R.observeFrom n [] t

theorem observeFrom_append (n : ℕ) (h x y : Transcript) :
    R.observeFrom n h (x++y) = if R.scan n h x then R.observeFrom n (h++x) y
      else R.observeFrom n h x := by
  induction x generalizing h with
  | nil => simp [scan]
  | cons e xs ih =>
    obtain ⟨m,r⟩ := e
    cases hs : R.senderOK n h m <;> cases hr : R.replyOK n h m r <;>
      simp [scan,observeFrom,hs,hr,ih,List.append_assoc]

theorem observe_after_abort {n : ℕ} {t : Transcript} (bad : R.valid n t = false)
    (later : Transcript) : R.observe n (t++later) = R.observe n t := by
  change R.scan n [] t = false at bad
  simpa only [observe,bad,Bool.false_eq_true,ite_false] using R.observeFrom_append n [] t later

theorem rejected {P : BitProtocol} {n : ℕ} {t : Transcript} (bad : R.valid n t = false)
    (later : Transcript) (b : Bool) (w : Message) :
    (R.protocol P).verify n (t++later) b w = false := by
  simp [protocol,valid_append,bad]

theorem silent {P : BitProtocol} {n : ℕ} {t : Transcript} (bad : R.valid n t = false)
    (later : Transcript) (b : Bool) (s : Bits (P.senderCoins n)) :
    (R.protocol P).send n b s (t++later) = [] := by simp [protocol,valid_append,bad]

private def step (P : BitProtocol) (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n))
    (r : Bits (P.receiverCoins n)) (t : Transcript) :=
  let m := P.send n b s t
  t ++ [(m,P.reply n r t m)]

private theorem honest_iterate (P : BitProtocol) (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n))
    (r : Bits (P.receiverCoins n)) (k : ℕ) (ok : R.valid n ((step P n b s r)^[k] []) = true) :
    (step (R.protocol P) n b s r)^[k] [] = (step P n b s r)^[k] [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at ok ⊢
    rw [Function.iterate_succ_apply']
    simp only [step,valid_snoc,Bool.and_eq_true] at ok
    rw [ih ok.1.1]
    simp [step,protocol,ok.1.1,ok.1.2]

theorem perfectlyCorrect (P : BitProtocol) (correct : PerfectlyCorrect P)
    (ok : ∀ n b s r, R.valid n (P.honestTranscript n b s r) = true) :
    PerfectlyCorrect (R.protocol P) := by
  intro n b s r
  have hx : (R.protocol P).honestTranscript n b s r = P.honestTranscript n b s r :=
    R.honest_iterate P n b s r _ (ok n b s r)
  change (R.protocol P).verify n _ b ((R.protocol P).openBit n b s _) = true
  rw [hx]
  simpa [protocol,ok n b s r] using correct n b s r

end Rule
end OwfCommit.PublicStop
