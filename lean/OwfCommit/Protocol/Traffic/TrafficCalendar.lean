import OwfCommit.Protocol.Traffic.PublicTraffic
import OwfCommit.Binding.WireSerialization

/-!
The same public message format covers the source and parent rows, the two branches of a
copy and the exceptional protocol with a single exchange. Local computation determines
the message at each scheduled step.
-/
namespace OwfCommit.TrafficCalendar
open PublicTraffic ExchangeGrammar NativeHonestTree InteractiveHashing NativeTape.Reader TwoPhaseCommitment
open private OwfCommit.ExchangeGrammar.blank OwfCommit.ExchangeGrammar.reject OwfCommit.ExchangeGrammar.direct
  OwfCommit.ExchangeGrammar.localNext OwfCommit.ExchangeGrammar.next from OwfCommit.Trees.ExchangeGrammar
set_option quotPrecheck false
noncomputable section

/-- A successful field with a public prescribed value has exactly that value. -/
def Fits (s : Slot) (m r : Message) : Prop :=
  (∀ w, s.sender = some w → m = w) ∧ (∀ w, s.receiver = some w → r = w)

structure Entry where
  rule : ExchangeRule
  slot : Slot
  agrees : ∀ m r, rule.accepts (m,r) = true → Fits slot m r

private def both (x : ExchangeRule) : Entry :=
  ⟨x,.both,by simp [Fits,Slot.both]⟩

private def receiver (p : Message → Bool) : Entry :=
  ⟨⟨List.isEmpty,p⟩,.fromReceiver,by
    intro m r h
    simpa [Fits,Slot.fromReceiver] using (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1)⟩

private def sender (p : Message → Bool) : Entry :=
  ⟨⟨p,List.isEmpty⟩,.fromSender,by
    intro m r h
    simpa [Fits,Slot.fromSender] using (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2)⟩

private def acknowledged (p : Message → Bool) : Entry :=
  ⟨⟨p,fun w => w == [true]⟩,.ack,by
    intro m r h
    simpa [Fits,Slot.ack] using (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2 : r = [true])⟩

private def silent : Entry :=
  ⟨OwfCommit.ExchangeGrammar.blank,.silent,by
    intro m r h
    simpa [Fits,Slot.silent] using And.intro (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1)
      (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2)⟩

def rows : (m k pos : ℕ) → List Entry
  | 0,_,_ => []
  | m+1,k,pos => receiver (fun w => (decodeRow (k+m) pos w).isSome) ::
      sender (fun w => w.length == 1) :: rows m k (pos+1)

theorem rows_rules (m k pos : ℕ) : (rows m k pos).map Entry.rule = rowRules m k pos := by
  induction m generalizing pos with
  | zero => rfl
  | succ m ih => simp [rows,rowRules,receiver,sender,ih]

def phase (jobs : Jobs) := jobs.flatMap (fun (_,N) => rows N.challenges N.outputWidth 0)

theorem phase_rules (jobs : Jobs) : (phase jobs).map Entry.rule = phaseRules jobs := by
  induction jobs with
  | nil => rfl
  | cons p rest ih => simp [phase,phaseRules,List.map_append,rows_rules] at ih ⊢; exact ih

def header (F : CopyFormat) := phase F.first ++
  [both ⟨fun w => w.length == F.outputWidth, fun w => w.length == F.keyWidth⟩,
   both ⟨fun w => w.length == F.digestWidth, fun w => w.length == 1⟩]

def suffix (F : CopyFormat) (b : Bool) := if b then
    acknowledged (fun w => decide (F.outputWidth ≤ w.length)) ::
      phase F.second ++ [sender (fun w => w.length == F.outputWidth)]
  else acknowledged (fun w => w.length == F.seedWidth+1) :: List.replicate (F.secondRounds+1) silent

def entry (F : CopyFormat) (t : Transcript) : Entry :=
  (header F ++ suffix F (F.choseSecond t))[t.length]?.getD (both OwfCommit.ExchangeGrammar.reject)

theorem entry_rule (F : CopyFormat) (t : Transcript) : (entry F t).rule = F.next t := by
  have eq (b : Bool) : (header F ++ suffix F b).map Entry.rule = F.rules b := by
    cases b <;> simp [header,suffix,CopyFormat.rules,CopyFormat.openerPrefix,CopyFormat.remaining,
      phase_rules,both,acknowledged,sender,silent]
  rw [CopyFormat.next,atExchange,← eq,List.getElem?_map,entry]
  cases (header F ++ suffix F (F.choseSecond t))[t.length]? <;> rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
local notation "cal" => ProtocolGrid.schedule K f

def schedule (n : ℕ) (t : Transcript) : Slot :=
  if fit : ThresholdParameters.output n 0 < n then
    let i := t.length / (cal).copies.span n
    if valid : i < (cal).copies.count n then
      let c : Fin ((cal).copies.count n) := ⟨i,valid⟩
      let fmt := copyFormat (shapeAt K f n fit ((cal).copies.pair n c).1) ((cal).setup n)
      (entry fmt ((cal).copies.readCopy n t c)).slot
    else .both
  else if t.isEmpty then .fromSender else .both

/-- Any field elided by the calendar is fixed by the concrete public
abort rules. Deviations remain in the lossless online transcript. -/
theorem guarded (n : ℕ) (t : Transcript) (m r : Message)
    (hm : (rule K f).senderOK n t m = true) (hr : (rule K f).replyOK n t m r = true) :
    Fits (schedule K f n t) m r := by
  change (OwfCommit.ExchangeGrammar.next K f n t).senderOK m = true at hm
  change (OwfCommit.ExchangeGrammar.next K f n t).replyOK r = true at hr
  unfold schedule OwfCommit.ExchangeGrammar.next at *
  split <;> rename_i h
  · dsimp only at *
    split <;> rename_i v
    · simp only [dite_eq_left h,dite_eq_left v] at hm hr
      unfold OwfCommit.ExchangeGrammar.localNext at hm hr
      apply Entry.agrees
      rw [entry_rule]
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hm).1,hr⟩
    · simp [Fits,Slot.both]
  · split <;> rename_i h'
    · simp only [dite_eq_right h,ite_eq_left h'] at hr
      change r.isEmpty = true at hr
      simpa [Fits,Slot.fromSender] using List.isEmpty_iff.mp hr
    · simp [Fits,Slot.both]

def codec (n : ℕ) := PublicTraffic.codec (schedule K f n)

end
end OwfCommit.TrafficCalendar
