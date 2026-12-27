import OwfCommit.Protocol.Traffic.CompactTranscript
import OwfCommit.Model.UniformPublicStop

/-!
Compress and restore the transcript across successive copies while preserving the
receiver's random tape and the sender's state.
-/
namespace OwfCommit.CompactCopies

open ExchangeGrammar CompactTranscript NativeSenderOpening
open scoped Classical

open private OwfCommit.PublicStop.Rule.honest_iterate from OwfCommit.Commitment.PublicStop

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

inductive Blocks : List CopyFormat → Type
  | remaining {formats} (wire : Transcript) : Blocks formats
  | copy {F formats} (head : Compact F) (tail : Blocks formats) : Blocks (F::formats)

def Blocks.unpack : {formats : List CopyFormat} → Blocks formats → Transcript
  | _, .remaining wire => wire
  | _, .copy head tail => restore head ++ tail.unpack

def Blocks.manuscript : {formats : List CopyFormat} → Blocks formats → Transcript
  | _, .remaining wire => wire
  | _, .copy head tail => manuscriptWire head ++ tail.manuscript

def Blocks.remainingWire : {formats : List CopyFormat} → Blocks formats → Transcript
  | _, .remaining wire => wire
  | _, .copy _ tail => tail.remainingWire

def Blocks.count : {formats : List CopyFormat} → Blocks formats → ℕ
  | _, .remaining _ => 0
  | _, .copy _ tail => tail.count+1

def Blocks.pack : (formats : List CopyFormat) → Transcript → Blocks formats
  | [], wire => .remaining wire
  | F::formats, wire =>
    match compact F (wire.take F.span) with
    | none => .remaining wire
    | some head => .copy head (Blocks.pack formats (wire.drop F.span))

theorem Blocks.unpack_pack (formats : List CopyFormat) (wire : Transcript) :
    (Blocks.pack formats wire).unpack = wire := by
  induction formats generalizing wire with
  | nil => rfl
  | cons F formats ih =>
    cases found : compact F (wire.take F.span) with
    | none => simp [Blocks.pack,found,Blocks.unpack]
    | some head =>
      simp only [Blocks.pack,found,Blocks.unpack,ih]
      rw [restore_compact found,List.take_append_drop]

private inductive Complete : List CopyFormat → Transcript → Prop
  | done : Complete [] []
  | next {F formats wire rest} (size : wire.length = F.span)
      (good : ExchangeGrammar.valid (F.rules (F.choseSecond wire)) wire = true)
      (later : Complete formats rest) : Complete (F::formats) (wire++rest)

private theorem complete_pack {formats : List CopyFormat} {wire : Transcript}
    (validCopies : Complete formats wire) :
    (Blocks.pack formats wire).count = formats.length ∧ (Blocks.pack formats wire).remainingWire = [] := by
  induction validCopies with
  | done => exact ⟨rfl,rfl⟩
  | @next F formats wire rest size good validCopies ih =>
    obtain ⟨c,read⟩ := compact_of_guarded F wire size good
    simpa [Blocks.pack,← size,read,Blocks.count,Blocks.remainingWire] using ih

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)

local notation "S" => ProtocolGrid.schedule K f
local notation "C₀" => (S).copies
local notation "R" => ExchangeGrammar.rule K f
local notation "P" => PublicTheorem.protocol K f

def formats (fit : ThresholdParameters.output n 0 < n) (i : ℕ) : ℕ → List CopyFormat
  | 0 => []
  | remaining+1 => if h : i < (C₀).count n then
      WireSerialization.formatAt K f n fit ⟨i,h⟩ :: formats fit (i+1) remaining
    else []

private theorem formats_length (fit : ThresholdParameters.output n 0 < n) (i fuel : ℕ)
    (within : i+fuel ≤ (C₀).count n) : (formats K f n fit i fuel).length = fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have live : i < (C₀).count n := by omega
    rw [formats,dite_eq_left live,List.length_cons,ih (i+1) (by omega)]

private theorem format_span (fit : ThresholdParameters.output n 0 < n) (i : Fin ((C₀).count n)) :
    (WireSerialization.formatAt K f n fit i).span = (C₀).span n := by
  let q := (C₀).pair n i
  have clock := (ExchangeGrammar.grammarAt K f n fit q.1 q.2).1
  change ProtocolGrid.firstClock (ExchangeGrammar.shapeAt K f n fit q.1)+3+
    ProtocolGrid.secondClock (ExchangeGrammar.shapeAt K f n fit q.1)+1 = _
  rw [clock.1,clock.2]
  rfl

private theorem scheduled_complete (fit : ThresholdParameters.output n 0 < n)
    (i fuel : ℕ) (before wire : Transcript) (within : i+fuel ≤ (C₀).count n)
    (begin : before.length = i * (C₀).span n) (left : wire.length = fuel * (C₀).span n)
    (guarded : (R).valid n (before++wire) = true) :
    Complete (formats K f n fit i fuel) wire := by
  induction fuel generalizing i before wire with
  | zero =>
    have empty : wire = [] := List.eq_nil_of_length_eq_zero (by simpa using left)
    subst wire
    exact .done
  | succ fuel ih =>
    have allowed : i < (C₀).count n := by omega
    let slot : Fin ((C₀).count n) := ⟨i,allowed⟩
    let span := (C₀).span n
    let head := wire.take span
    let tail := wire.drop span
    have all : (before++head)++tail = before++wire := by
      rw [List.append_assoc]
      exact congrArg (before++·) (List.take_append_drop span wire)
    have split : span + fuel*span = wire.length := by
      rw [left,Nat.succ_mul,Nat.add_comm]
    have size : head.length = span := by
      rw [show head.length = min span wire.length from List.length_take,← split,
        Nat.min_eq_left (Nat.le_add_right ..)]
    have rest : tail.length = fuel*span := by
      rw [show tail.length = wire.length-span from List.length_drop,← split,Nat.add_sub_cancel_left]
    have safe : (R).valid n (before++head) = true := by
      rw [← all,PublicStop.Rule.valid_append,Bool.and_eq_true] at guarded
      exact guarded.1
    have good := WireSerialization.guarded_copy_grammar K f n fit slot begin size.le safe
    have soon : (before++head).length = (i+1)*span := by
      rw [List.length_append,begin,size,Nat.succ_mul]
    rw [formats,dite_eq_left allowed,← List.take_append_drop span wire]
    exact .next (size.trans (format_span K f n fit slot).symm) good
      (ih (i+1) (before++head) tail (by omega) soon rest (all.symm ▸ guarded))

/-- Completed copies that parse are stored compactly. The first suffix
that cannot be parsed is held verbatim, including any failed packets. -/
inductive History where
  | direct (wire : Transcript)
  | normal (fit : ThresholdParameters.output n 0 < n)
      (copies : Blocks (formats K f n fit 0 ((C₀).count n)))

def pack (wire : Transcript) : History K f n :=
  if fit : ThresholdParameters.output n 0 < n then
    .normal fit (Blocks.pack (formats K f n fit 0 ((C₀).count n)) wire)
  else .direct wire

def unpack (_clock : ℕ) : History K f n → Transcript
  | .direct wire => wire
  | .normal _ copies => copies.unpack

def manuscript : History K f n → Transcript
  | .direct wire => wire
  | .normal _ copies => copies.manuscript

def copyCount : History K f n → ℕ
  | .direct _ => 0
  | .normal _ copies => copies.count

def remainingWire : History K f n → Transcript
  | .direct wire => wire
  | .normal _ copies => copies.remainingWire

@[simp] theorem unpack_pack (j : ℕ) (wire : Transcript) :
    unpack K f n j (pack K f n wire) = wire := by
  unfold pack
  split
  · exact Blocks.unpack_pack _ wire
  · rfl

theorem all_copies (fit : ThresholdParameters.output n 0 < n) (wire : Transcript)
    (size : wire.length = (C₀).count n * (C₀).span n) (guarded : (R).valid n wire = true) :
    copyCount K f n (pack K f n wire) = (C₀).count n ∧ remainingWire K f n (pack K f n wire) = [] := by
  have complete := scheduled_complete K f n fit 0 ((C₀).count n) [] wire (by omega) (by simp) size
    (by simpa using guarded)
  have encoded := complete_pack complete
  simpa [pack,fit,copyCount,remainingWire,formats_length K f n fit 0 ((C₀).count n) (by omega)] using encoded

structure SavedPosition (A : Circuit) where
  history : History K f n
  tape : Bits ((P).receiverCoins n)
  control : A.Control
  state : ProverInstruments.State A.memory

def savePosition {A : Circuit} (p : Position A P n) : SavedPosition K f n A :=
  ⟨pack K f n p.transcript,p.tape,p.control,p.state⟩

def recoverPosition {A : Circuit} (p : SavedPosition K f n A) : Position A P n :=
  ⟨p.tape,unpack K f n ((P).rounds n) p.history,p.control,p.state⟩

@[simp] theorem recover_save {A : Circuit} (p : Position A P n) :
    recoverPosition K f n (savePosition K f n p) = p := by
  cases p
  simp [recoverPosition,savePosition]

private abbrev native (A : Circuit) :=
  NativeSenderOpening.run A P n (UniformPublicStop.live K f P n)

def measured (A : Circuit) : PMF (Option (SavedPosition K f n A)) :=
  (native K f n A).map (Option.map (savePosition K f n))

/-- On the actual guarded sender, restoring the compact position preserves
the joint law of the public history, private tape, control and posterior. -/
theorem measured_restore (A : Circuit) :
    (measured K f n A).map (Option.map (recoverPosition K f n)) = native K f n A := by
  rw [measured,PMF.map_comp]
  have eq : Option.map (recoverPosition K f n) ∘ Option.map (savePosition K f n) =
      (id : Option (Position A P n) → _) := by
    funext p
    cases p <;> simp
  rw [eq,PMF.map_id]

private theorem native_rounds (fit : ThresholdParameters.output n 0 < n) :
    (P).rounds n = (C₀).count n * (C₀).span n := by
  change (if (S).normal n then (C₀).count n * (C₀).span n else 1) = _
  simp [(ProtocolGrid.normal_iff K f n).mpr fit]

theorem measured_complete (A : Circuit) (fit : ThresholdParameters.output n 0 < n) (p : SavedPosition K f n A)
    (hit : some p ∈ (measured K f n A).support) :
    copyCount K f n p.history = (C₀).count n ∧ remainingWire K f n p.history = [] := by
  rw [measured,PMF.mem_support_map_iff] at hit
  obtain ⟨out,seen,eq⟩ := hit
  rcases out with _ | row
  · cases eq
  · cases eq
    change some row ∈ (NativeSenderOpening.run A P n (UniformPublicStop.live K f P n)).support at seen
    rw [UniformPublicStop.stopping K f P n] at seen
    have final := NativeSenderOpening.stopped_reachable A (StoppedSecurity.padded K f) n R seen
    exact all_copies K f n fit row.transcript (final.1.trans (native_rounds K f n fit)) final.2

/-- The honest sender and receiver below are the actual guarded wire
protocol for the selected tapes, including the exceptional direct branch. -/
theorem honest_wire (b : Bool) (s : Bits ((P).senderCoins n)) (r : Bits ((P).receiverCoins n)) :
    (P).honestTranscript n b s r = (StoppedSecurity.padded K f).honestTranscript n b s r :=
  OwfCommit.PublicStop.Rule.honest_iterate R (StoppedSecurity.padded K f) n b s r _
    (ExchangeGrammar.honestValid K f n b s r)

theorem honest_complete (fit : ThresholdParameters.output n 0 < n)
    (b : Bool) (s : Bits ((P).senderCoins n)) (r : Bits ((P).receiverCoins n)) :
    let view := pack K f n ((P).honestTranscript n b s r)
    copyCount K f n view = (C₀).count n ∧ remainingWire K f n view = [] := by
  dsimp only
  rw [honest_wire K f n]
  have normal : (C₀).normal n = true := (ProtocolGrid.normal_iff K f n).mpr fit
  have raw : (StoppedSecurity.padded K f).honestTranscript n b s r =
      (C₀).completed n b s r ((C₀).count n) := (C₀).honest_normal n b s r normal
  apply all_copies K f n fit
  · rw [raw]
    exact (C₀).completed_length n b s r _ le_rfl
  · exact ExchangeGrammar.honestValid K f n b s r

private def honestTapes : PMF (Bits ((P).senderCoins n) × Bits ((P).receiverCoins n)) :=
  (PMF.uniformOfFintype (Bits ((P).senderCoins n))).bind fun s =>
    (PMF.uniformOfFintype (Bits ((P).receiverCoins n))).map (s,·)

/-- The honest public transcript is sampled with the original private
sender and receiver tapes, and the joint law can be restored. -/
def honestMeasured (b : Bool) :
    PMF (History K f n × (Bits ((P).senderCoins n) × Bits ((P).receiverCoins n))) :=
  (honestTapes K f n).map fun (s,r) => (pack K f n ((P).honestTranscript n b s r),s,r)

theorem honest_distribution (b : Bool) :
    (honestMeasured K f n b).map (fun (h,s,r) => (unpack K f n ((P).rounds n) h,s,r)) =
      (honestTapes K f n).map (fun (s,r) => ((P).honestTranscript n b s r,s,r)) := by
  rw [honestMeasured,PMF.map_comp]
  apply congrArg (PMF.map · (honestTapes K f n))
  funext pair
  obtain ⟨s,r⟩ := pair
  simp

/-- The public stop scanner makes the first offending packet available
even though the sender-opening PMF itself reports an undifferentiated abort. -/
inductive Observation where
  | complete (history : History K f n)
  | invalidSender (history : History K f n) (word : Message)
  | invalidReply (history : History K f n) (word reply : Message)

def packObservation : PublicStop.Rule.Observation → Observation K f n
  | .complete t => .complete (pack K f n t)
  | .invalidSender t word => .invalidSender (pack K f n t) word
  | .invalidReply t word reply => .invalidReply (pack K f n t) word reply

def recoverObservation : Observation K f n → PublicStop.Rule.Observation
  | .complete t => .complete (unpack K f n 0 t)
  | .invalidSender t word => .invalidSender (unpack K f n 0 t) word
  | .invalidReply t word reply => .invalidReply (unpack K f n 0 t) word reply

theorem recover_observation (wire : Transcript) :
    recoverObservation K f n (packObservation K f n ((R).observe n wire)) = (R).observe n wire := by
  generalize (R).observe n wire = out
  cases out <;> simp [packObservation,recoverObservation]

end
end OwfCommit.CompactCopies
