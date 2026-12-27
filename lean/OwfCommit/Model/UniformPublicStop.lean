import OwfCommit.Protocol.PublicTheorem
import OwfCommit.Protocol.Traffic.UniformHonestCalendar

/-! The public interpreter uses a bounded scan of the actual grid grammar.
The first-opening checks are charged when the branch-two gate is reached. -/
namespace OwfCommit.UniformPublicStop

open TwoPhaseCommitment ExchangeGrammar
noncomputable section

open private OwfCommit.ExchangeGrammar.next OwfCommit.ExchangeGrammar.localNext
  OwfCommit.ExchangeGrammar.reject OwfCommit.ExchangeGrammar.direct from OwfCommit.Trees.ExchangeGrammar
open private OwfCommit.HonestTapeCost.Poly OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.add from OwfCommit.Trees.HonestTapeCost

private abbrev Poly := OwfCommit.HonestTapeCost.Poly

structure Check where
  accepted : Bool
  firstCalls : ℕ

private def firstCheck {H input r₁ r₂ sender receiver}
    (T : TreeCode H input r₁ r₂ sender receiver) (S : CopySetup H input)
    (t : Transcript) (m : Message) : Check :=
  if t.length = r₁+2 ∧ (t[r₁+1]?).map Prod.snd = some [true] then
    ⟨((S.parseHeader (r₁ := r₁) t).bind fun head => S.checkedFirst T t head m).isSome,1⟩
  else ⟨true,0⟩

@[simp] private theorem firstCheck_accepted {H input r₁ r₂ sender receiver}
    (T : TreeCode H input r₁ r₂ sender receiver) (S : CopySetup H input)
    (t : Transcript) (m : Message) : (firstCheck T S t m).accepted = openingGate T S t m := by
  unfold firstCheck openingGate
  split <;> rfl

private theorem firstCheck_calls {H input r₁ r₂ sender receiver}
    (T : TreeCode H input r₁ r₂ sender receiver) (S : CopySetup H input)
    (t : Transcript) (m : Message) : (firstCheck T S t m).firstCalls ≤ 1 := by
  unfold firstCheck
  split <;> simp

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

private abbrev calendar := ProtocolGrid.schedule K f
private abbrev R := ExchangeGrammar.rule K f
private abbrev P := PublicTheorem.protocol K f

/-- Check one exchange at the slot selected by the existing public schedule. -/
def exchange (n : ℕ) (t : Transcript) (m r : Message) : Check :=
  if h : ThresholdParameters.output n 0 < n then
    let T := calendar K f
    let C := T.copies
    let i := t.length / C.span n
    if validIndex : i < C.count n then
      let j : Fin (C.count n) := ⟨i,validIndex⟩
      let copy := C.pair n j
      let localTrace := C.readCopy n t j
      let format := copyFormat (shapeAt K f n h copy.1) (T.setup n)
      let step := format.next localTrace
      if step.senderOK m then
        let first := firstCheck (T.tree n copy.1 copy.2) (T.setup n) localTrace m
        ⟨first.accepted && step.replyOK r, first.firstCalls⟩
      else ⟨false,0⟩
    else ⟨false,0⟩
  else if t.isEmpty then
    ⟨OwfCommit.ExchangeGrammar.direct.senderOK m && OwfCommit.ExchangeGrammar.direct.replyOK r,0⟩
  else ⟨false,0⟩

theorem exchange_accepted (n : ℕ) (t : Transcript) (m r : Message) :
    (exchange K f n t m r).accepted = ((R K f).senderOK n t m && (R K f).replyOK n t m r) := by
  change _ = ((OwfCommit.ExchangeGrammar.next K f n t).senderOK m &&
    (OwfCommit.ExchangeGrammar.next K f n t).replyOK r)
  unfold exchange OwfCommit.ExchangeGrammar.next
  split
  · dsimp only
    split
    · simp only [OwfCommit.ExchangeGrammar.localNext]
      split <;> simp_all only [firstCheck_accepted,Bool.true_and,Bool.false_and]
    · rfl
  · split <;> rfl

theorem exchange_calls (n : ℕ) (t : Transcript) (m r : Message) :
    (exchange K f n t m r).firstCalls ≤ 1 := by
  unfold exchange
  split
  · dsimp only
    split
    · split
      · exact firstCheck_calls ..
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · split <;> exact Nat.zero_le _

private theorem reject_full (n : ℕ) (t : Transcript) (m : Message)
    (full : (P K f).rounds n ≤ t.length) : (R K f).senderOK n t m = false := by
  change (OwfCommit.ExchangeGrammar.next K f n t).senderOK m = false
  unfold OwfCommit.ExchangeGrammar.next
  split
  · rename_i normal
    have rule : (calendar K f).normal n = true := (ProtocolGrid.normal_iff K f n).mpr normal
    change (if (calendar K f).normal n then
      (calendar K f).copies.count n * (calendar K f).copies.span n else 1) ≤ t.length at full
    simp only [rule, ite_true] at full
    have late : ¬ t.length / (calendar K f).copies.span n < (calendar K f).copies.count n :=
      not_lt_of_ge ((Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).2 full)
    dsimp only
    simp only [dite_eq_right late, OwfCommit.ExchangeGrammar.reject]
  · rename_i fallback
    have rule : (calendar K f).normal n = false := Bool.eq_false_iff.mpr
      (fun h => fallback ((ProtocolGrid.normal_iff K f n).mp h))
    change (if (calendar K f).normal n then
      (calendar K f).copies.count n * (calendar K f).copies.span n else 1) ≤ t.length at full
    simp only [rule, Bool.false_eq_true, ite_false] at full
    cases t with
    | nil => simp at full
    | cons => rfl

structure Scan where
  accepted : Bool
  exchanges : ℕ
  firstCalls : ℕ

/-- Scan at most the declared number of rounds. Test for an extra exchange
without examining its contents, and stop at the first failed exchange. -/
def scan (n : ℕ) : ℕ → Transcript → Transcript → Scan
  | _, _, [] => ⟨true,0,0⟩
  | 0, _, _ :: _ => ⟨false,0,0⟩
  | fuel+1, history, (m,r) :: rest =>
    let here := exchange K f n history m r
    if here.accepted then
      let tail := scan n fuel (history ++ [(m,r)]) rest
      ⟨tail.accepted,tail.exchanges+1,tail.firstCalls+here.firstCalls⟩
    else ⟨false,1,here.firstCalls⟩

theorem scan_accepted (n fuel : ℕ) (history t : Transcript)
    (clock : (P K f).rounds n ≤ history.length + fuel) :
    (scan K f n fuel history t).accepted = (R K f).scan n history t := by
  induction fuel generalizing history t with
  | zero =>
    cases t with
    | nil => rfl
    | cons head rest =>
      obtain ⟨m,r⟩ := head
      have full := reject_full K f n history m (by simpa using clock)
      simp only [scan,PublicStop.Rule.scan,full,Bool.false_and]
  | succ fuel ih =>
    cases t with
    | nil => rfl
    | cons head rest =>
      obtain ⟨m,r⟩ := head
      simp only [scan,PublicStop.Rule.scan]
      cases check : (exchange K f n history m r).accepted with
      | false =>
        have bad := (exchange_accepted K f n history m r).symm.trans check
        simp only [bad,Bool.false_and,Bool.false_eq_true,ite_false]
      | true =>
        have ok := (exchange_accepted K f n history m r).symm.trans check
        simp only [ok,Bool.true_and,ite_true]
        exact ih _ _ (by simpa [Nat.add_comm, Nat.add_left_comm] using clock)

theorem scan_budget (n fuel : ℕ) (history t : Transcript) :
    (scan K f n fuel history t).firstCalls ≤ (scan K f n fuel history t).exchanges ∧
    (scan K f n fuel history t).exchanges ≤ fuel := by
  induction fuel generalizing history t with
  | zero => cases t <;> simp [scan]
  | succ fuel ih =>
    cases t with
    | nil => simp [scan]
    | cons head rest =>
      obtain ⟨m,r⟩ := head
      simp only [scan]
      have here := exchange_calls K f n history m r
      split
      · obtain ⟨opens,rounds⟩ := ih (history ++ [(m,r)]) rest
        exact ⟨Nat.add_le_add opens here, Nat.succ_le_succ rounds⟩
      · exact ⟨here, Nat.succ_le_succ (Nat.zero_le fuel)⟩

def run (n : ℕ) (t : Transcript) : Scan := scan K f n ((P K f).rounds n) [] t

/-- This predicate is selected for an interpreter of this fixed public grid. -/
def live (_ : BitProtocol) (n : ℕ) (t : Transcript) : Bool := (run K f n t).accepted

theorem stopping (Q : BitProtocol) (n : ℕ) : live K f Q n = (R K f).valid n := by
  funext t
  exact scan_accepted K f n _ [] t (by simp)

/-- A cached public flag can be updated after each exchange. Once an
exchange has failed, the new exchange is left unread. -/
def advance (n : ℕ) (t : Transcript) (prior : Bool) (m r : Message) : Bool :=
  prior && (exchange K f n t m r).accepted

theorem advance_live (Q : BitProtocol) (n : ℕ) (t : Transcript) (m r : Message) :
    advance K f n t (live K f Q n t) m r = live K f Q n (t ++ [(m,r)]) := by
  simp only [advance,stopping,exchange_accepted,PublicStop.Rule.valid_snoc,Bool.and_assoc]

/-- The honest wire operations use the same bounded predicate as the
interpreter. They invoke the native sender, reply, opening and verifier. -/
def protocol : BitProtocol :=
  let base := StoppedSecurity.padded K f
  let valid := live K f base
  { rounds := base.rounds
    senderCoins := base.senderCoins
    receiverCoins := base.receiverCoins
    send := fun n b s t => if valid n t then base.send n b s t else []
    reply := fun n r t m => if valid n t && (R K f).senderOK n t m then base.reply n r t m else []
    openBit := fun n b s t => if valid n t then base.openBit n b s t else []
    verify := fun n t b w => valid n t && base.verify n t b w }

theorem protocol_eq : protocol K f = P K f := by
  have valid : live K f (StoppedSecurity.padded K f) = (R K f).valid :=
    funext fun n => stopping K f _ n
  simp only [protocol,valid,PublicStop.Rule.protocol]

theorem run_budget (n : ℕ) (t : Transcript) :
    (run K f n t).firstCalls ≤ (run K f n t).exchanges ∧
    (run K f n t).exchanges ≤ (P K f).rounds n :=
  scan_budget K f n _ [] t

/-- Both the honest tape widths and the bounded public-stop scan use a common
polynomial bound when the external encodings have polynomial width. -/
theorem polynomial (hash : Poly F.input) (image : Poly d) (key : Poly K.width) :
    ∃ c l : ℕ, ∀ n t, (P K f).senderCoins n + (P K f).receiverCoins n +
      (run K f n t).exchanges + (run K f n t).firstCalls ≤ c*(n+1)^l := by
  have senderAndRounds := HonestTapeCost.protocolPolynomial K f (R K f) hash image
  have receiver := UniformHonestCalendar.receiverTapePolynomial K f (R K f) hash image key
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mono := @OwfCommit.HonestTapeCost.Poly.mono
  have bound := add (add senderAndRounds receiver)
    (mono senderAndRounds fun n => Nat.le_add_left _ _)
  obtain ⟨c,l,h⟩ := bound
  refine ⟨c,l,fun n t => ?_⟩
  have budget := run_budget K f n t
  exact (show (P K f).senderCoins n + (P K f).receiverCoins n +
    (run K f n t).exchanges + (run K f n t).firstCalls ≤
      ((P K f).senderCoins n + (P K f).rounds n) + (P K f).receiverCoins n + (P K f).rounds n by omega).trans (h n)

/-- When an honest run checks both directions of every round, plus the
reveal and verification, every scanner call has the same public ceiling. -/
theorem session_budget (n : ℕ) (sender receiver : Fin ((P K f).rounds n) → Transcript)
    (reveal verify : Transcript) :
    (∑ i, ((run K f n (sender i)).exchanges + (run K f n (receiver i)).exchanges)) +
      (run K f n reveal).exchanges + (run K f n verify).exchanges ≤
        2 * ((P K f).rounds n + 1) * (P K f).rounds n := by
  have all : (∑ i, ((run K f n (sender i)).exchanges + (run K f n (receiver i)).exchanges)) ≤
      (P K f).rounds n * ((P K f).rounds n + (P K f).rounds n) := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum fun i _ => Nat.add_le_add (run_budget K f n (sender i)).2
        (run_budget K f n (receiver i)).2 :
        ∑ i, ((run K f n (sender i)).exchanges + (run K f n (receiver i)).exchanges) ≤
          ∑ _ : Fin ((P K f).rounds n), ((P K f).rounds n + (P K f).rounds n))
  exact (Nat.add_le_add (Nat.add_le_add all (run_budget K f n reveal).2)
    (run_budget K f n verify).2).trans_eq (by ring)

end
end OwfCommit.UniformPublicStop
