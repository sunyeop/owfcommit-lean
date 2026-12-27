import OwfCommit.Protocol.Traffic.TrafficCalendar

/-! The public field schedule can be read from the clock and a single
branch bit. The chronological rule lists are used only in the proof. -/
namespace OwfCommit.TrafficCursor

open PublicTraffic ExchangeGrammar NativeHonestTree InteractiveHashing NativeTape.Reader
open SharedCommitment TwoPhaseCommitment
set_option quotPrecheck false

open private OwfCommit.TrafficCalendar.receiver OwfCommit.TrafficCalendar.sender
  OwfCommit.TrafficCalendar.silent from OwfCommit.Protocol.Traffic.TrafficCalendar

def paritySlot (tick : ℕ) : Slot :=
  if tick % 2 = 0 then .fromReceiver else .fromSender

private def tailSlot (second tick : ℕ) (choseSecond : Unit → Bool) : Slot :=
  if tick ≤ second then
    if choseSecond () then
      if tick < second then paritySlot tick else .fromSender
    else .silent
  else .both

/-- Select the public fields at a local copy tick. The branch reader is only
called after the opening acknowledgment, while this copy is active. -/
def select (first second tick : ℕ) (choseSecond : Unit → Bool) : Slot :=
  if tick < first then paritySlot tick else
    match tick-first with
    | 0 => .both
    | 1 => .both
    | 2 => .ack
    | j+3 => tailSlot second j choseSecond

private theorem rows_length (m k p : ℕ) : (TrafficCalendar.rows m k p).length = 2*m := by
  rw [← List.length_map (f := TrafficCalendar.Entry.rule), TrafficCalendar.rows_rules, rowRules_length]

private theorem phase_length (jobs : Jobs) : (TrafficCalendar.phase jobs).length = NativeTreeProtocol.clock jobs := by
  rw [← List.length_map (f := TrafficCalendar.Entry.rule), TrafficCalendar.phase_rules, phaseRules_length]

private theorem row_slot (m k p i : ℕ) :
    ((TrafficCalendar.rows m k p)[i]?).map TrafficCalendar.Entry.slot =
      if i < 2*m then some (paritySlot i) else none := by
  induction m generalizing p i with
  | zero => simp [TrafficCalendar.rows]
  | succ m ih =>
    cases i with
    | zero => simp [TrafficCalendar.rows, paritySlot, OwfCommit.TrafficCalendar.receiver]
    | succ i =>
      cases i with
      | zero => simp [TrafficCalendar.rows, paritySlot, OwfCommit.TrafficCalendar.sender]; omega
      | succ i =>
        simp only [TrafficCalendar.rows, List.getElem?_cons_succ, ih, paritySlot]
        simp only [show i+1+1 < 2*(m+1) ↔ i < 2*m by omega,
          show (i+1+1)%2 = i%2 by omega]

private theorem phase_slot (jobs : Jobs) (i : ℕ) :
    ((TrafficCalendar.phase jobs)[i]?).map TrafficCalendar.Entry.slot =
      if i < NativeTreeProtocol.clock jobs then some (paritySlot i) else none := by
  induction jobs generalizing i with
  | nil => simp [TrafficCalendar.phase, NativeTreeProtocol.clock]
  | cons job jobs ih =>
    let c := job.2.challenges
    have clock : NativeTreeProtocol.clock (job :: jobs) = 2*c + NativeTreeProtocol.clock jobs := rfl
    change ((TrafficCalendar.rows c job.2.outputWidth 0 ++ TrafficCalendar.phase jobs)[i]?).map
      TrafficCalendar.Entry.slot = _
    rw [clock]
    by_cases before : i < 2*c
    · rw [List.getElem?_append_left (by simpa only [rows_length] using before), row_slot,
        ite_eq_left before, ite_eq_left (by omega)]
    · rw [List.getElem?_append_right (by simpa only [rows_length] using Nat.le_of_not_gt before),
        rows_length, ih]
      have inRange : i-2*c < NativeTreeProtocol.clock jobs ↔ i < 2*c + NativeTreeProtocol.clock jobs := by omega
      have mod : (i-2*c)%2 = i%2 := by omega
      simp only [paritySlot, mod, inRange]

private theorem tail_slot (F : CopyFormat) (b : Bool) (i : ℕ) :
    (((TrafficCalendar.suffix F b).tail[i]?).map TrafficCalendar.Entry.slot).getD .both =
      tailSlot F.secondRounds i (fun _ => b) := by
  cases b
  · by_cases h : i ≤ F.secondRounds
    · have valid : i < F.secondRounds+1 := by omega
      simp [TrafficCalendar.suffix, tailSlot, h, valid,
        OwfCommit.TrafficCalendar.silent]
    · have late : ¬ i < F.secondRounds+1 := by omega
      simp [TrafficCalendar.suffix, tailSlot, h, late]
  · change (((TrafficCalendar.phase F.second ++ [OwfCommit.TrafficCalendar.sender _])[i]?).map
      TrafficCalendar.Entry.slot).getD .both = _
    by_cases h : i < F.secondRounds
    · rw [List.getElem?_append_left (by exact (phase_length F.second).symm ▸ h), phase_slot]
      have hc : i < NativeTreeProtocol.clock F.second := h
      simp only [tailSlot, ite_eq_left h.le, ite_eq_left h, ite_eq_left hc, ite_true, Option.getD_some]
    · rw [List.getElem?_append_right (by exact (phase_length F.second).symm ▸ Nat.le_of_not_gt h), phase_length]
      by_cases atEnd : i = F.secondRounds
      · subst i
        simp [tailSlot, CopyFormat.secondRounds, OwfCommit.TrafficCalendar.sender]
      · have late : ¬ i ≤ F.secondRounds := by omega
        have off : ¬ i-NativeTreeProtocol.clock F.second < 1 := by
          change ¬ i-F.secondRounds < 1
          omega
        rw [List.getElem?_eq_none (by simpa only [List.length_cons, List.length_nil] using Nat.le_of_not_gt off)]
        simp [tailSlot, late]

private theorem suffix_slot (F : CopyFormat) (b : Bool) (i : ℕ) :
    ((((TrafficCalendar.header F ++ TrafficCalendar.suffix F b)[i]?).map
      TrafficCalendar.Entry.slot).getD .both) = select F.firstRounds F.secondRounds i (fun _ => b) := by
  rw [TrafficCalendar.header, List.append_assoc]
  by_cases h : i < F.firstRounds
  · rw [List.getElem?_append_left (by exact (phase_length F.first).symm ▸ h), phase_slot]
    have hc : i < NativeTreeProtocol.clock F.first := h
    simp only [select, ite_eq_left h, ite_eq_left hc, Option.getD_some]
  · rw [List.getElem?_append_right (by exact (phase_length F.first).symm ▸ Nat.le_of_not_gt h), phase_length]
    simp only [select, ite_eq_right h]
    rw [show NativeTreeProtocol.clock F.first = F.firstRounds from rfl]
    generalize i - F.firstRounds = j
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => cases b <;> rfl
        | succ j =>
          change (((TrafficCalendar.suffix F b)[j+1]?).map TrafficCalendar.Entry.slot).getD .both =
            tailSlot F.secondRounds j (fun _ => b)
          cases b
          · simpa [TrafficCalendar.suffix] using tail_slot F false j
          · simpa [TrafficCalendar.suffix] using tail_slot F true j

/-- The selector agrees with the original field calendar, including malformed
transcripts, the end of a copy, and either branch. -/
theorem select_entry (F : CopyFormat) (t : Transcript) :
    select F.firstRounds F.secondRounds t.length (fun _ => F.choseSecond t) =
      (TrafficCalendar.entry F t).slot := by
  rw [← suffix_slot]
  unfold TrafficCalendar.entry
  cases (TrafficCalendar.header F ++ TrafficCalendar.suffix F (F.choseSecond t))[t.length]? <;> rfl

def choseSecond (first : ℕ) (receiverAt : ℕ → Option Message) : Bool :=
  receiverAt (first+1) == some [true]

/-- Use a global tick and a receiver-field reader. The input reader need only
support the one read of the active copy's branch reply. -/
def selectAt (first second span count tick : ℕ) (receiverAt : ℕ → Option Message) : Slot :=
  let copy := tick / span
  if copy < count then
    select first second (tick % span) (fun _ => choseSecond first (fun i => receiverAt (copy*span+i)))
  else .both

private theorem readCopy_length (C : Copies) (n : ℕ) (t : Transcript) (i : Fin (C.count n))
    (current : i.val = t.length / C.span n) : (C.readCopy n t i).length = t.length % C.span n := by
  have decomp : t.length % C.span n + i.val * C.span n = t.length := by
    rw [current, Nat.mul_comm (t.length / C.span n)]
    exact Nat.mod_add_div _ _
  simp only [Copies.readCopy, List.length_take, List.length_drop]
  rw [show t.length - i.val*C.span n = t.length % C.span n by omega,
    Nat.min_eq_right (Nat.mod_lt _ (Nat.zero_lt_succ _)).le]

theorem choseSecond_readCopy (C : Copies) (F : CopyFormat) (n : ℕ) (t : Transcript)
    (i : Fin (C.count n)) (room : F.firstRounds+1 < C.span n) :
    F.choseSecond (C.readCopy n t i) =
      choseSecond F.firstRounds (fun k => (t[i.val*C.span n+k]?).map Prod.snd) := by
  unfold CopyFormat.choseSecond Copies.readCopy choseSecond
  rw [List.getElem?_take, ite_eq_left room, List.getElem?_drop]

section Grid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

private noncomputable abbrev grid := ProtocolGrid.schedule K f

/-- For normal lengths the cursor can consume the existing copy metadata
directly, without decoding the copy index into thresholds. -/
theorem selectAt_eq (n : ℕ) (t : Transcript) (normal : ThresholdParameters.output n 0 < n) :
    selectAt ((grid K f).firstRounds n) ((grid K f).secondRounds n) ((grid K f).copies.span n)
      ((grid K f).copies.count n) t.length (fun k => (t[k]?).map Prod.snd) =
        TrafficCalendar.schedule K f n t := by
  let A := grid K f
  let C := A.copies
  let span := C.span n
  let i := t.length / span
  unfold TrafficCalendar.schedule
  rw [dite_eq_left normal]
  change (if i < C.count n then
    select (A.firstRounds n) (A.secondRounds n) (t.length % span)
      (fun _ => choseSecond (A.firstRounds n) (fun j => (t[i*span+j]?).map Prod.snd)) else .both) = _
  by_cases inside : i < C.count n
  · let j : Fin (C.count n) := ⟨i,inside⟩
    let fmt := copyFormat (shapeAt K f n normal (C.pair n j).1) (A.setup n)
    have clocks : fmt.firstRounds = A.firstRounds n ∧ fmt.secondRounds = A.secondRounds n :=
      (grammarAt K f n normal (C.pair n j).1 (C.pair n j).2).1
    have room : fmt.firstRounds+1 < C.span n := by
      rw [clocks.1]
      change A.firstRounds n+1 < A.firstRounds n+3+A.secondRounds n+1
      omega
    rw [ite_eq_left inside, dite_eq_left inside]
    change _ = (TrafficCalendar.entry fmt (C.readCopy n t j)).slot
    rw [← select_entry, readCopy_length C n t j rfl, choseSecond_readCopy C fmt n t j room,
      clocks.1, clocks.2]
  · rw [ite_eq_right inside, dite_eq_right inside]

end Grid

open ThresholdParameters in
/-- The exchanges of one regular subtree, computed once per depth. -/
def regularRounds (n d : ℕ) : ℕ → ℕ
  | 0 => 2*(7*(max n d)-output n 0)
  | j+1 => 7*regularRounds n d j + 2*(7*(7*output n j)-output n (j+1))

open ThresholdParameters in
/-- Both phases have this duration at every public threshold of the same size. -/
def phaseRounds (n d roots : ℕ) : ℕ :=
  roots * regularRounds n d (depth n) + 2*(7*(roots*k n)-roots)

private theorem clock_append (l r : Jobs) :
    NativeTreeProtocol.clock (l ++ r) = NativeTreeProtocol.clock l + NativeTreeProtocol.clock r := by
  simp [NativeTreeProtocol.clock]

private theorem clock_flat {m : ℕ} (jobs : Fin m → Jobs) :
    NativeTreeProtocol.clock (List.ofFn jobs).flatten = ∑ i, NativeTreeProtocol.clock (jobs i) := by
  simp [NativeTreeProtocol.clock, List.map_flatten, List.map_ofFn, List.sum_flatten, List.sum_ofFn]

private theorem first_parent {m : ℕ} (id : ℕ) (p q : NodeSpec) (ch : Fin m → Shape) :
    ProtocolGrid.firstClock (.parent id p q m ch) = (∑ i, ProtocolGrid.firstClock (ch i)) + p.rounds := by
  simp only [ProtocolGrid.firstClock, firstSources, firstParents, clock_append, clock_flat, Finset.sum_add_distrib]
  rw [← Nat.add_assoc]
  rfl

private theorem second_parent {m : ℕ} (id : ℕ) (p q : NodeSpec) (ch : Fin m → Shape) :
    ProtocolGrid.secondClock (.parent id p q m ch) = (∑ i, ProtocolGrid.secondClock (ch i)) + q.rounds := by
  simp only [ProtocolGrid.secondClock, secondOrder, clock_append, clock_flat]
  rfl

open ThresholdParameters in
private theorem regular_clock {n N : ℕ} (d : ℕ) (θ : Grid n N) (normal : output n 0 < n) (l id : ℕ) :
    let tree := Shape.regular (widths d θ normal) l id
    ProtocolGrid.firstClock tree = regularRounds n d l ∧ ProtocolGrid.secondClock tree = regularRounds n d l := by
  induction l generalizing id with
  | zero => constructor <;> rfl
  | succ l ih =>
    dsimp only [Shape.regular]
    rw [first_parent, second_parent]
    simp only [fun j => (ih j).1, fun j => (ih j).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact ⟨rfl,rfl⟩

open ThresholdParameters in
theorem tree_clock {n N : ℕ} (d : ℕ) (θ : Grid n N) (normal : output n 0 < n) (positive : 0 < N) :
    ProtocolGrid.firstClock (ThresholdParameters.tree d θ normal positive) = phaseRounds n d N ∧
      ProtocolGrid.secondClock (ThresholdParameters.tree d θ normal positive) = phaseRounds n d N := by
  unfold ThresholdParameters.tree Shape.thresholdTree
  rw [first_parent, second_parent]
  simp only [fun j => (regular_clock d θ normal (depth n) j).1,
    fun j => (regular_clock d θ normal (depth n) j).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨rfl,rfl⟩

open ThresholdParameters in
def copyCount (n roots : ℕ) : ℕ := n * 7^(depth n) * (roots+1) * SequentialSoundness.logSquaredRounds n

open ThresholdParameters in
theorem grid_clocks {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (normal : output n 0 < n) :
    (grid K f).firstRounds n = phaseRounds n (d n) (F.width n) ∧
      (grid K f).secondRounds n = phaseRounds n (d n) (F.width n) := by
  let θ := ProtocolGrid.firstVariant (N := (grid K f).inputPred n + 1) normal
  have width := ProtocolGrid.inputWidth K f n (by omega : 1 ≤ n)
  obtain ⟨first,second⟩ := tree_clock (d n) θ normal (Nat.zero_lt_succ _)
  have phase := congrArg (phaseRounds n (d n)) width
  exact ⟨(ProtocolGrid.firstRounds_selected K f n normal θ).trans (first.trans phase),
    (ProtocolGrid.secondRounds_selected K f n normal θ).trans (second.trans phase)⟩

open ThresholdParameters in
theorem grid_copyCount {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (normal : output n 0 < n) :
    (grid K f).copies.count n = copyCount n (F.width n) := by
  change ((grid K f).componentsPred n+1) * ((grid K f).repetitionsPred n+1) = _
  rw [ProtocolGrid.components_normal K f n normal, ProtocolGrid.repetitionCount K f n]
  rfl

/-- Arithmetic cursor with a random-access interface to the existing
transcript. A caller can maintain the tick and supply its own indexed storage. -/
def scheduleAt (n d roots tick : ℕ) (receiverAt : ℕ → Option Message) : Slot :=
  if ThresholdParameters.output n 0 < n then
    let clock := phaseRounds n d roots
    selectAt clock clock (clock+3+clock+1) (copyCount n roots) tick receiverAt
  else if tick = 0 then .fromSender else .both

/-- The list adapter does no rule-list, shape, or copy-prefix construction. -/
def schedule (n d roots : ℕ) (t : Transcript) : Slot :=
  scheduleAt n d roots t.length (fun k => (t[k]?).map Prod.snd)

theorem schedule_eq {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (t : Transcript) :
    schedule n (d n) (F.width n) t = TrafficCalendar.schedule K f n t := by
  unfold schedule scheduleAt
  by_cases normal : ThresholdParameters.output n 0 < n
  · rw [ite_eq_left normal, ← selectAt_eq K f n t normal, grid_copyCount K f n normal]
    obtain ⟨first,second⟩ := grid_clocks K f n normal
    change _ = selectAt ((grid K f).firstRounds n) ((grid K f).secondRounds n)
      ((grid K f).firstRounds n+3+(grid K f).secondRounds n+1) _ _ _
    rw [first, second]
  · rw [ite_eq_right normal, TrafficCalendar.schedule, dite_eq_right normal]
    cases t <;> rfl

/-- With a stored array, cursor evaluation uses its size and at most one
indexed transcript read. -/
def scheduleArray (n d roots : ℕ) (t : Array (Message × Message)) : Slot :=
  scheduleAt n d roots t.size (fun k => (t[k]?).map Prod.snd)

theorem scheduleArray_eq {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (t : Array (Message × Message)) :
    scheduleArray n (d n) (F.width n) t = TrafficCalendar.schedule K f n t.toList := by
  rw [← schedule_eq K f n t.toList]
  simp only [scheduleArray, schedule, Array.length_toList, Array.getElem?_toList]

def codec (n d roots : ℕ) := PublicTraffic.codec (schedule n d roots)

theorem codec_eq {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) : codec n (d n) (F.width n) = TrafficCalendar.codec K f n :=
  congrArg PublicTraffic.codec (funext (schedule_eq K f n))

end OwfCommit.TrafficCursor
