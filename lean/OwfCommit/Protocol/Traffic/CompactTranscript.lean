import OwfCommit.Binding.WireComposition

/-! The compact record of one complete copy retains all meaningful public
messages, including the choice and the opening of the selected branch. -/
namespace OwfCommit.CompactTranscript

open NativeTape.Reader NativeTreeProtocol NativeHonestTree ExchangeGrammar WireComposition
open scoped Classical

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem decodePhase_eq_some (jobs : Jobs) (wire : Transcript) (ts : Log jobs)
    (read : decodePadded jobs wire = some ts) : wire = padded jobs ts := by
  induction jobs generalizing wire with
  | nil =>
    cases ts
    cases wire with
    | nil => rfl
    | cons x xs => simp [decodePadded] at read
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    obtain ⟨τ,ts⟩ := ts
    cases head : WireSerialization.decodeJob N.challenges N.outputWidth 0 (wire.take N.rounds) with
    | none => simp [decodePadded,head] at read
    | some a =>
      cases tail : decodePadded jobs (wire.drop N.rounds) with
      | none => simp [decodePadded,head,tail] at read
      | some b =>
        simp only [decodePadded,head,tail,Option.pure_def] at read
        obtain ⟨rfl,rfl⟩ := read
        rw [← List.take_append_drop N.rounds wire,WireSerialization.decodeJob_eq_some.mp head,
          ih _ _ tail]
        rfl

theorem phase_decode (jobs : Jobs) (wire : Transcript) (size : wire.length = clock jobs)
    (valid : phaseValid jobs wire = true) : ∃ ts, decodePadded jobs wire = some ts := by
  induction jobs generalizing wire with
  | nil =>
    obtain rfl : wire = [] := List.eq_nil_of_length_eq_zero size
    exact ⟨(),rfl⟩
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    change wire.length = N.rounds + clock jobs at size
    have first : (wire.take N.rounds).length = N.rounds := by
      rw [List.length_take,size,Nat.min_eq_left (Nat.le_add_right ..)]
    have last : (wire.drop N.rounds).length = clock jobs := by
      rw [List.length_drop,size,Nat.add_sub_cancel_left]
    change ExchangeGrammar.valid (rowRules N.challenges N.outputWidth 0 ++ phaseRules jobs) wire = true at valid
    rw [← List.take_append_drop N.rounds wire,valid_append _ _ _ _ (first.trans (rowRules_length ..).symm),
      Bool.and_eq_true] at valid
    obtain ⟨τ,head⟩ := (WireSerialization.completed_job_iff _ _ _ _).mp ⟨valid.1,first⟩
    obtain ⟨ts,tail⟩ := ih _ last valid.2
    exact ⟨(τ,ts),by simp [decodePadded,head,tail]⟩

structure Compact (F : CopyFormat) where
  first : Log F.first
  maskKey : Message × Message
  digestChoice : Message × Message
  firstOpening : Message × Message
  second : Option (Log F.second × (Message × Message))

def envelope {F : CopyFormat} (c : Compact F) : Transcript :=
  [c.maskKey,c.digestChoice,c.firstOpening]

/-- The manuscript transcript exposes exactly the row/answer exchanges
and the three envelope exchanges, followed by a second branch if selected. -/
def manuscriptWire {F : CopyFormat} (c : Compact F) : Transcript :=
  manuscript F.first c.first ++ envelope c ++
    c.second.elim [] (fun (ts,last) => manuscript F.second ts ++ [last])

def restore {F : CopyFormat} (c : Compact F) : Transcript :=
  padded F.first c.first ++ envelope c ++
    c.second.elim (WireSerialization.branchOnePadding F) (fun (ts,last) => padded F.second ts ++ [last])

theorem restore_length {F : CopyFormat} (c : Compact F) : (restore c).length = F.span := by
  cases c with
  | mk ft a b z second =>
    cases second <;> simp [restore,envelope,WireSerialization.branchOnePadding,CopyFormat.span,
      CopyFormat.firstRounds,CopyFormat.secondRounds,Nat.add_assoc] <;> omega

private def read (F : CopyFormat) (wire : Transcript) : Option (Compact F) := do
  let first ← decodePadded F.first (wire.take F.firstRounds)
  match wire.drop F.firstRounds with
  | a :: b :: c :: rest =>
    if b.2 == [true] then do
      let second ← decodePadded F.second (rest.take F.secondRounds)
      match rest.drop F.secondRounds with
      | [last] => pure ⟨first,a,b,c,some (second,last)⟩
      | _ => none
    else if rest = WireSerialization.branchOnePadding F then
      pure ⟨first,a,b,c,none⟩
    else none
  | _ => none

/-- Check that the parsed copy accounts for the exact original bytes. -/
def compact (F : CopyFormat) (wire : Transcript) : Option (Compact F) := do
  let c ← read F wire
  if restore c = wire then some c else none

theorem restore_compact {F : CopyFormat} {wire : Transcript} {c : Compact F}
    (decoded : compact F wire = some c) : restore c = wire := by
  unfold compact at decoded
  cases h : read F wire with
  | none => simp [h] at decoded
  | some out =>
    rw [h] at decoded
    change (if restore out = wire then some out else none) = some c at decoded
    split at decoded
    · cases Option.some.inj decoded
      assumption
    · contradiction

private theorem branch_append (F : CopyFormat) (first : Transcript) (a b c : Message × Message)
    (rest : Transcript) (size : first.length = F.firstRounds) :
    F.choseSecond (first ++ a :: b :: c :: rest) = (b.2 == [true]) := by
  simp only [CopyFormat.choseSecond,← size,List.getElem?_append_right (by omega : first.length ≤ first.length+1),
    Nat.add_sub_cancel_left,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some]
  rfl

private theorem first_valid (F : CopyFormat) (first : Transcript) (a b c : Message × Message)
    (rest : Transcript) (size : first.length = F.firstRounds)
    (valid : ExchangeGrammar.valid (F.rules (F.choseSecond (first ++ a :: b :: c :: rest)))
      (first ++ a :: b :: c :: rest) = true) : phaseValid F.first first = true := by
  simp only [CopyFormat.rules,CopyFormat.openerPrefix,List.append_assoc] at valid
  rw [valid_append _ _ _ _ (size.trans (phaseRules_length _).symm),Bool.and_eq_true] at valid
  exact valid.1

private theorem second_valid (F : CopyFormat) (first : Transcript) (a b c : Message × Message)
    (rest : Transcript) (size : first.length = F.firstRounds) (yes : (b.2 == [true]) = true)
    (length : F.secondRounds ≤ rest.length)
    (valid : ExchangeGrammar.valid (F.rules (F.choseSecond (first ++ a :: b :: c :: rest)))
      (first ++ a :: b :: c :: rest) = true) : phaseValid F.second (rest.take F.secondRounds) = true := by
  rw [branch_append F first a b c rest size,yes] at valid
  simp only [CopyFormat.rules,CopyFormat.openerPrefix,CopyFormat.remaining,ite_true,List.append_assoc] at valid
  rw [valid_append _ _ _ _ (size.trans (phaseRules_length _).symm),Bool.and_eq_true] at valid
  have restValid := valid.2
  simp only [List.cons_append,List.nil_append,ExchangeGrammar.valid,Bool.and_eq_true] at restValid
  have tail := restValid.2.2.2
  have part : (rest.take F.secondRounds).length = (phaseRules F.second).length := by
    rw [List.length_take,Nat.min_eq_left length,phaseRules_length]
    rfl
  rw [← List.take_append_drop F.secondRounds rest,valid_append _ _ _ _ part,Bool.and_eq_true] at tail
  exact tail.1

theorem compact_of_guarded (F : CopyFormat) (wire : Transcript) (size : wire.length = F.span)
    (guarded : ExchangeGrammar.valid (F.rules (F.choseSecond wire)) wire = true) :
    ∃ c, compact F wire = some c := by
  let first := wire.take F.firstRounds
  have firstSize : first.length = F.firstRounds := by
    rw [show first.length = min F.firstRounds wire.length from List.length_take,size,CopyFormat.span]
    omega
  have room : 3 ≤ (wire.drop F.firstRounds).length := by
    rw [List.length_drop,size,CopyFormat.span]
    omega
  obtain ⟨a,b,c,rest,after⟩ : ∃ a b c rest, wire.drop F.firstRounds = a :: b :: c :: rest := by
    generalize wire.drop F.firstRounds = t at room
    rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> simp at room
    exact ⟨a,b,c,rest,rfl⟩
  have split : first ++ a :: b :: c :: rest = wire := by
    rw [← after]
    exact List.take_append_drop ..
  have valid : ExchangeGrammar.valid (F.rules (F.choseSecond (first ++ a :: b :: c :: rest)))
      (first ++ a :: b :: c :: rest) = true := split.symm ▸ guarded
  obtain ⟨τ,head⟩ := phase_decode F.first first firstSize (first_valid F first a b c rest firstSize valid)
  have firstBytes := decodePhase_eq_some F.first first τ head
  have restSize : rest.length = F.secondRounds+1 := by
    rw [← split,List.length_append,firstSize,CopyFormat.span] at size
    simp only [List.length_cons] at size
    omega
  by_cases yes : (b.2 == [true]) = true
  · let second := rest.take F.secondRounds
    have secondSize : second.length = F.secondRounds := by
      rw [show second.length = min F.secondRounds rest.length from List.length_take,restSize,
        Nat.min_eq_left (Nat.le_succ _)]
    obtain ⟨ts,decoded⟩ := phase_decode F.second second secondSize
      (second_valid F first a b c rest firstSize yes ((Nat.le_succ _).trans_eq restSize.symm) valid)
    obtain ⟨last,lastWord⟩ : ∃ last, rest.drop F.secondRounds = [last] := by
      have length : (rest.drop F.secondRounds).length = 1 := by
        rw [List.length_drop,restSize]
        omega
      generalize rest.drop F.secondRounds = tail at length
      rcases tail with _ | ⟨last,_ | ⟨t,ts⟩⟩ <;> simp at length
      exact ⟨last,rfl⟩
    let out : Compact F := ⟨τ,a,b,c,some (ts,last)⟩
    have native : restore out = wire := by
      have secondBytes := decodePhase_eq_some F.second second ts decoded
      have endBlock : second ++ [last] = rest := by
        rw [← lastWord]
        exact List.take_append_drop ..
      simp only [out,restore,envelope,Option.elim_some,← firstBytes,← secondBytes]
      rw [List.append_assoc,endBlock]
      exact split
    refine ⟨out,?_⟩
    simp [compact,read,show wire.take F.firstRounds = first from rfl,head,after,yes,
      show rest.take F.secondRounds = second from rfl,decoded,lastWord,native,out]
  · have no : F.choseSecond wire = false := by
      rw [← split,branch_append F first a b c rest firstSize]
      exact Bool.eq_false_iff.mpr yes
    have tail := WireSerialization.branchOne_padding no size guarded
    have restWire : wire.drop (F.firstRounds+3) = rest := by
      rw [← List.drop_drop,after]
      rfl
    rw [restWire] at tail
    let out : Compact F := ⟨τ,a,b,c,none⟩
    have native : restore out = wire := by
      simpa [out,restore,envelope,← firstBytes,← tail,List.append_assoc] using split
    exact ⟨out,by simp [compact,read,show wire.take F.firstRounds = first from rfl,
      head,after,yes,tail,native,out]⟩

end
end OwfCommit.CompactTranscript
