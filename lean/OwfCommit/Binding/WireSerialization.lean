import OwfCommit.Binding.GuardedJobIH

/-! The native guards recognize exactly the serialization of a completed
triangular job. Branch one has a unique legal reserved suffix. -/
namespace OwfCommit.WireSerialization

open InteractiveHashing NativeHonestTree NativeTape.Reader NativeSenderOpening TwoPhaseCommitment
open ExchangeGrammar CausalIH PrivateStopping
open scoped Classical
open private OwfCommit.NativeHonestTree.encodeRow_of_decode from OwfCommit.Trees.NativeHonestTree
open private OwfCommit.ExchangeGrammar.valid_expand_decode OwfCommit.ExchangeGrammar.blank OwfCommit.ExchangeGrammar.reject from OwfCommit.Trees.ExchangeGrammar
open private OwfCommit.ExchangeGrammar.next_copy OwfCommit.ExchangeGrammar.localNext OwfCommit.ExchangeGrammar.next from OwfCommit.Trees.ExchangeGrammar

noncomputable section

/-- Remove the empty prompt and acknowledgment fields, then read the
ordinary triangular row and response sequence. -/
def decodeJob (m k position : ℕ) (wire : Transcript) : Option (PublicTranscript m k) :=
  (TreeCandidates.compress wire).bind (decodeFrom m k position)

@[simp] theorem decodeJob_exchanges {m k : ℕ} (position : ℕ) (t : PublicTranscript m k) :
    decodeJob m k position (exchanges position t) = some t := by
  simp only [decodeJob,← expand_ih,TreeCandidates.compress_expand,Option.bind_some,decodeFrom_encodeFrom]

private theorem expand_of_compress {wire raw : Transcript}
    (read : TreeCandidates.compress wire = some raw) : expand raw = wire := by
  induction wire using TreeCandidates.compress.induct generalizing raw with
  | case1 =>
    obtain rfl := Option.some.inj read
    rfl
  | case2 row answer rest ih =>
    cases tail : TreeCandidates.compress rest with
    | none => simp [TreeCandidates.compress,tail] at read
    | some t =>
      simp only [TreeCandidates.compress,tail,Option.map_some,Option.some.injEq] at read
      obtain rfl := read
      have decoded := ih tail
      unfold expand at decoded ⊢
      simp [decoded]
  | case3 bad empty pair =>
    rw [TreeCandidates.compress.eq_3 bad empty pair] at read
    cases read

private theorem encode_of_decode {m k position : ℕ} {raw : Transcript} {t : PublicTranscript m k}
    (read : decodeFrom m k position raw = some t) : encodeFrom position t = raw := by
  fun_induction decodeFrom m k position raw with
  | case1 =>
    cases Option.some.inj read
    rfl
  | case2 m k position bit row rest ih =>
    cases head : decodeRow (k+m) position row with
    | none => simp [head] at read
    | some h =>
      cases tail : decodeFrom m k (position+1) rest with
      | none => simp [head,tail] at read
      | some u =>
        rw [head,tail] at read
        obtain rfl := Option.some.inj read
        simp only [encodeFrom,OwfCommit.NativeHonestTree.encodeRow_of_decode head,ih tail]
  | case3 => cases read

/-- Successful decoding is unique, and restores the exact bytes of every
row and answer in their original chronological order. -/
theorem decodeJob_eq_some {m k position : ℕ} {wire : Transcript} {t : PublicTranscript m k} :
    decodeJob m k position wire = some t ↔ wire = exchanges position t := by
  constructor
  · intro read
    unfold decodeJob at read
    cases raw : TreeCandidates.compress wire with
    | none => simp [raw] at read
    | some r =>
      rw [raw,Option.bind_some] at read
      rw [← expand_ih,encode_of_decode read,expand_of_compress raw]
  · rintro rfl
    exact decodeJob_exchanges _ _

private theorem grammar_exchanges {m k : ℕ} (position : ℕ) (t : PublicTranscript m k) :
    valid (rowRules m k position) (exchanges position t) = true := by
  rw [← expand_ih]
  exact (OwfCommit.ExchangeGrammar.valid_expand_decode position _ (decodeFrom_encodeFrom position t)).1

/-- The complete, accepted guarded job consists of exactly two wire
exchanges per manuscript row. Every dummy field is empty. -/
theorem completed_job_iff (m k position : ℕ) (wire : Transcript) :
    (valid (rowRules m k position) wire = true ∧ wire.length = 2*m) ↔
      ∃ t, decodeJob m k position wire = some t := by
  constructor
  · rintro ⟨grammar,size⟩
    induction m generalizing position wire with
    | zero =>
      obtain rfl : wire = [] := List.eq_nil_of_length_eq_zero size
      exact ⟨(),rfl⟩
    | succ m ih =>
      rcases wire with _ | ⟨⟨prompt,word⟩,_ | ⟨⟨reply,ack⟩,tail⟩⟩
      · simp at size
      · simp at size
        omega
      · simp only [rowRules,valid,ExchangeRule.accepts,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at grammar
        rcases grammar with ⟨⟨rfl,formed⟩,⟨replyWidth,rfl⟩,goodTail⟩
        obtain ⟨row,read⟩ := Option.isSome_iff_exists.mp formed
        rcases reply with _ | ⟨bit,rest⟩
        · contradiction
        have empty : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj replyWidth)
        subst rest
        have tailSize : tail.length = 2*m := by simp at size; omega
        obtain ⟨t,done⟩ := ih (position+1) tail goodTail tailSize
        refine ⟨((row,bit),t),decodeJob_eq_some.mpr ?_⟩
        rw [decodeJob_eq_some.mp done,← OwfCommit.NativeHonestTree.encodeRow_of_decode read]
        rfl
  · rintro ⟨t,decoded⟩
    rw [decodeJob_eq_some.mp decoded]
    exact ⟨grammar_exchanges position t,exchanges_length position t⟩

theorem nonempty_prompt_rejected (m k position : ℕ) (prompt row : Message) (tail : Transcript)
    (nonempty : prompt ≠ []) : valid (rowRules (m+1) k position) ((prompt,row) :: tail) = false := by
  cases prompt <;> simp_all [rowRules,valid,ExchangeRule.accepts]

theorem nonempty_ack_rejected (m k position : ℕ) (row answer ack : Message) (tail : Transcript)
    (nonempty : ack ≠ []) : valid (rowRules (m+1) k position) (([],row) :: (answer,ack) :: tail) = false := by
  cases ack <;> simp_all [rowRules,valid,ExchangeRule.accepts]

section BranchOne

/-- Branch one reserves these slots in the fixed-round wire grammar. -/
def branchOnePadding (F : CopyFormat) : Transcript := List.replicate (F.secondRounds+1) ([],[])

private def branchOneFront (F : CopyFormat) : ExchangeRules :=
  F.openerPrefix ++ [⟨fun w => w.length == F.seedWidth+1, fun w => w == [true]⟩]

private theorem front_length (F : CopyFormat) : (branchOneFront F).length = F.firstRounds+3 := by
  simp [branchOneFront,F.openerPrefix_length]

private theorem branchOne_rules (F : CopyFormat) : F.rules false =
    branchOneFront F ++ List.replicate (F.secondRounds+1) OwfCommit.ExchangeGrammar.blank := by
  simp [CopyFormat.rules,CopyFormat.remaining,branchOneFront,List.append_assoc]

private theorem blank_iff (k : ℕ) (tail : Transcript) (size : tail.length = k) :
    valid (List.replicate k OwfCommit.ExchangeGrammar.blank) tail = true ↔ tail = List.replicate k ([],[]) := by
  induction k generalizing tail with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero size; simp
  | succ k ih =>
    rcases tail with _ | ⟨⟨word,reply⟩,tail⟩
    · simp at size
    have tailSize : tail.length = k := Nat.succ.inj size
    simp only [List.replicate_succ,valid,ExchangeRule.accepts,Bool.and_eq_true,
      ih tail tailSize,List.cons.injEq,Prod.mk.injEq]
    simp only [OwfCommit.ExchangeGrammar.blank,List.isEmpty_iff]

/-- A legal branch-one envelope has exactly one legal completed suffix. -/
theorem branchOne_completion_iff (F : CopyFormat) (front tail : Transcript)
    (size : front.length = F.firstRounds+3) :
    (valid (F.rules false) (front++tail) = true ∧ (front++tail).length = F.span) ↔
      (valid (F.rules false) front = true ∧ tail = branchOnePadding F) := by
  have frontSize : front.length = (branchOneFront F).length := size.trans (front_length F).symm
  have frontValid : valid (F.rules false) front = valid (branchOneFront F) front := by
    simpa only [List.append_nil,valid_empty,Bool.and_true,branchOne_rules] using
      (valid_append (branchOneFront F) (List.replicate (F.secondRounds+1) OwfCommit.ExchangeGrammar.blank) front [] frontSize)
  rw [frontValid,branchOne_rules,valid_append _ _ _ _ frontSize,Bool.and_eq_true]
  constructor
  · intro ⟨⟨head,next⟩,complete⟩
    have tailSize : tail.length = F.secondRounds+1 := by
      rw [List.length_append,size,CopyFormat.span] at complete
      omega
    exact ⟨head,(blank_iff _ _ tailSize).mp next⟩
  · rintro ⟨head,rfl⟩
    have tailSize : (branchOnePadding F).length = F.secondRounds+1 := List.length_replicate
    refine ⟨⟨head,(blank_iff _ _ tailSize).mpr rfl⟩,?_⟩
    rw [List.length_append,size,tailSize,CopyFormat.span]
    omega

/-- Once the finite branch-one envelope is fixed, the guard admits only the
canonical suffix on a completed copy. -/
theorem branchOne_padding {F : CopyFormat} {wire : Transcript}
    (branch : F.choseSecond wire = false) (length : wire.length = F.span)
    (grammar : valid (F.rules (F.choseSecond wire)) wire = true) :
    wire.drop (F.firstRounds+3) = branchOnePadding F := by
  have len : (wire.take (F.firstRounds+3)).length = (branchOneFront F).length := by
    rw [List.length_take,length,front_length]
    exact Nat.min_eq_left (by unfold CopyFormat.span; omega)
  rw [branch,branchOne_rules,← List.take_append_drop (F.firstRounds+3) wire,valid_append _ _ _ _ len] at grammar
  have tailLength : (wire.drop (F.firstRounds+3)).length = F.secondRounds+1 := by
    rw [List.length_drop,length,CopyFormat.span]
    omega
  exact (blank_iff _ _ tailLength).mp (Bool.and_eq_true_iff.mp grammar).2

end BranchOne

section GuardedCopy

private theorem scan_slot (R : PublicStop.Rule) (n : ℕ) (prior block : Transcript)
    (checked : R.scan n prior block = true) (j : ℕ) (within : j < block.length) :
    R.senderOK n (prior++block.take j) block[j].1 = true ∧
      R.replyOK n (prior++block.take j) block[j].1 block[j].2 = true := by
  induction block generalizing prior j with
  | nil => simp at within
  | cons packet block ih =>
    obtain ⟨word,reply⟩ := packet
    have here : R.senderOK n prior word = true ∧ R.replyOK n prior word reply = true := by
      simp only [PublicStop.Rule.scan,Bool.and_eq_true] at checked
      tauto
    have rest : R.scan n (prior++[(word,reply)]) block = true := by
      simp only [PublicStop.Rule.scan,Bool.and_eq_true] at checked
      tauto
    cases j with
    | zero => simpa using here
    | succ j =>
      simpa only [List.take_succ_cons,List.getElem_cons_succ,List.append_assoc,List.singleton_append] using
        ih (prior++[(word,reply)]) rest j (Nat.lt_of_succ_lt_succ within)

private theorem grammar_of_slots (rules : ExchangeRules) (block : Transcript)
    (slot : ∀ (j : ℕ) (within : j < block.length), (atExchange rules j).accepts block[j] = true) :
    valid rules block = true := by
  induction block generalizing rules with
  | nil => simp
  | cons packet block ih =>
    have head := slot 0 (Nat.zero_lt_succ _)
    cases rules with
    | nil =>
      simp [atExchange,OwfCommit.ExchangeGrammar.reject,ExchangeRule.accepts] at head
    | cons check next =>
      have first : check.accepts packet = true := by simpa [atExchange] using head
      change (check.accepts packet && valid next block) = true
      apply Bool.and_eq_true_iff.mpr
      refine ⟨first,ih next (fun j within => ?_)⟩
      simpa [atExchange] using slot (j+1) (Nat.succ_lt_succ within)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (fit : ThresholdParameters.output n 0 < n)
private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n))

abbrev formatAt : CopyFormat :=
  copyFormat (shapeAt K f n fit ((A K f).copies.pair n i).1) ((A K f).setup n)

private theorem span_eq : (formatAt K f n fit i).span = (A K f).copies.span n := by
  let copy := (A K f).copies.pair n i
  have clocks := (grammarAt K f n fit copy.1 copy.2).1
  change ProtocolGrid.firstClock (shapeAt K f n fit copy.1)+3+
    ProtocolGrid.secondClock (shapeAt K f n fit copy.1)+1 = _
  rw [clocks.1,clocks.2]
  rfl

/-- A surviving block at a real copy boundary passed that copy's native
message grammar, even with an arbitrary preceding sender transcript. -/
theorem guarded_copy_grammar {prior wire : Transcript}
    (begin : prior.length = i.val * (A K f).copies.span n)
    (within : wire.length ≤ (A K f).copies.span n)
    (checked : (rule K f).valid n (prior++wire) = true) :
    valid ((formatAt K f n fit i).rules ((formatAt K f n fit i).choseSecond wire)) wire = true := by
  rw [PublicStop.Rule.valid_append,Bool.and_eq_true] at checked
  apply grammar_of_slots
  intro j inside
  have passes := scan_slot (rule K f) n prior wire checked.2 j inside
  have room : (wire.take j).length < (A K f).copies.span n := by
    rw [List.length_take,Nat.min_eq_left inside.le]
    exact inside.trans_le within
  change (OwfCommit.ExchangeGrammar.next K f n (prior++wire.take j)).senderOK wire[j].1 = true ∧
    (OwfCommit.ExchangeGrammar.next K f n (prior++wire.take j)).replyOK wire[j].2 = true at passes
  rw [OwfCommit.ExchangeGrammar.next_copy K f n fit i prior (wire.take j) begin room] at passes
  change (((formatAt K f n fit i).next (wire.take j)).senderOK wire[j].1 && _) = true ∧
    ((formatAt K f n fit i).next (wire.take j)).replyOK wire[j].2 = true at passes
  rw [← CopyFormat.next_eq_atExchange _ wire j inside]
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp passes.1).1,passes.2⟩

/-- A completed branch-one copy in the actual guarded transcript has the
unique empty reserved suffix. -/
theorem guarded_branchOne_padding {prior wire : Transcript}
    (begin : prior.length = i.val * (A K f).copies.span n)
    (size : wire.length = (A K f).copies.span n)
    (checked : (rule K f).valid n (prior++wire) = true)
    (branch : (formatAt K f n fit i).choseSecond wire = false) :
    wire.drop ((formatAt K f n fit i).firstRounds+3) = branchOnePadding (formatAt K f n fit i) :=
  branchOne_padding branch (size.trans (span_eq K f n fit i).symm)
    (guarded_copy_grammar K f n fit i begin size.le checked)

/-- Read the same unique suffix directly from a full guarded transcript. -/
theorem guarded_readCopy_padding (t : Transcript)
    (size : (i.val+1) * (A K f).copies.span n ≤ t.length)
    (checked : (rule K f).valid n t = true)
    (branch : (formatAt K f n fit i).choseSecond ((A K f).copies.readCopy n t i) = false) :
    (((A K f).copies.readCopy n t i).drop ((formatAt K f n fit i).firstRounds+3)) =
      branchOnePadding (formatAt K f n fit i) := by
  let span := (A K f).copies.span n
  let off := i.val * span
  let before := t.take off
  let wire := (A K f).copies.readCopy n t i
  have enough : off+span ≤ t.length := by simpa [off,span,Nat.succ_mul] using size
  have clock : before.length = off := by simp [before,List.length_take,Nat.min_eq_left (by omega : off ≤ t.length)]
  have wireSize : wire.length = span := by
    change ((t.drop off).take span).length = span
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have extension : (before++wire) ++ ((t.drop off).drop span) = t := by
    change (t.take off ++ (t.drop off).take span) ++ ((t.drop off).drop span) = t
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  rw [← extension,PublicStop.Rule.valid_append,Bool.and_eq_true] at checked
  exact guarded_branchOne_padding K f n fit i clock wireSize checked.1 branch

end GuardedCopy

section JobLaw

open NativeTreeProtocol GuardedJobIH

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (A K f).normal n = true)
  (i : Fin ((A K f).copies.count n)) (prior later : Jobs) (id : ℕ) (N : NodeSpec)

/-- Decoding the reached guarded job gives exactly the row/bit law of the
measured causal sender on uniform triangular rows, including aborts. -/
theorem guarded_job_projection
    (partition : ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)
    (p : Row D) (reached : p.transcript.length = jobClock K f n normal i prior) :
    let j := jobClock K f n normal i prior
    (ParentCountingLaw.freshRows D (rule K f) n N.challenges N.outputWidth 0 j (some p)).map
      (fun o => o.bind fun q => decodeJob N.challenges N.outputWidth 0 ((q.transcript.drop j).take (2*N.challenges))) =
    ((wireSender C ((rule K f).valid n) j).run N.challenges N.outputWidth 0 (wireState D p)).map
      (Option.map Prod.fst) := by
  dsimp only
  rw [wireSender_run,Nat.mul_zero,Nat.add_zero]
  have law := congrArg (PMF.map (Option.map Prod.fst)) (job_wire K f D n normal i prior later id N partition p reached)
  simp only [PMF.map_comp] at law
  have read : Option.map Prod.fst ∘ readJob D N.challenges N.outputWidth 0 (jobClock K f n normal i prior) =
      fun o => o.bind fun q => decodeJob N.challenges N.outputWidth 0
        ((q.transcript.drop (jobClock K f n normal i prior)).take (2*N.challenges)) := by
    funext o
    cases o with
    | none => rfl
    | some q => simp [readJob,decodeJob,Function.comp_def,Option.map_map]
  have dropState : Option.map Prod.fst ∘
      Option.map (fun (x : PublicTranscript N.challenges N.outputWidth × WireState C) =>
        (x.1,putMemory D p.memory x.2)) = Option.map Prod.fst := by
    funext o
    cases o <;> rfl
  rw [read,dropState] at law
  exact law

end JobLaw

end
end OwfCommit.WireSerialization
