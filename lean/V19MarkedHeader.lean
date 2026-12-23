import V19PendingPrefix
import V19MarkedDraw
import V19ScheduledRecorder

/-! Identify the final wire header with the physical first-hit mark. -/
namespace OwfCommit.V19MarkedHeader

open ProverInstruments NativeSenderOpening TwoPhaseCommitment PrefixExecution
open V19PrivateStopping V19RecordedFirstHit V19KeyInjection V19BranchExecution
open scoped Classical
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (active : Active A n)

/-- The original first-hit transcript, physical reply, and private predicate
are retained even though the sender may perform later exchanges. -/
structure Facts (tape : Tape A n) (h : Hit D A n) (p : Row D) : Prop where
  activeCopy : active h.copy = true
  clock : h.transcript.length = answerAt A n h.copy
  honest : V19SenderKey.Answered (R.protocol A.copies.protocol) n tape h.transcript
  reply : wire A n R tape h.transcript h.emission.digest = [h.branch]
  selected : h.branch = choose h.copy h.transcript h.emission.digest h.emission.memory
  extendsWire : ∃ tail, p.transcript = h.transcript ++ [(h.emission.digest,[h.branch])] ++ tail

private theorem answer_transcript (t : Transcript) (e : Emission D) (r : Message) {p : Row D}
    (accepted : answer D n R t e r = some p) : p.transcript = t ++ [(e.digest,r)] := by
  dsimp only [answer] at accepted
  split at accepted
  · cases accepted
    rfl
  · contradiction

private theorem search_facts (tape : Tape A n) (j : ℕ) (prior : Row D) (out : Option (Emission D))
    (clock : prior.transcript.length = j)
    (honest : V19SenderKey.Answered (R.protocol A.copies.protocol) n tape prior.transcript)
    {h : Hit D A n} {p : Row D}
    (found : (search D A n R choose tape j prior active out).firstHit = some h)
    (live : (search D A n R choose tape j prior active out).row = some p) :
    Facts D A n R choose active tape h p := by
  cases out with
  | none => cases found
  | some e =>
    simp only [search] at found live
    generalize packet : wire A n R tape prior.transcript e.digest = r at found live
    cases accepted : answer D n R prior.transcript e r with
    | none => simp [accepted] at found
    | some q =>
      cases scheduledCopy : scheduled A n j with
      | none => simp [accepted,scheduledCopy] at found
      | some i =>
        by_cases selected : active i = true
        · cases r with
          | nil => simp [accepted,scheduledCopy,selected] at found
          | cons b tail =>
            cases tail with
            | nil =>
              simp only [accepted,scheduledCopy,selected,ite_true] at found live
              by_cases hit : b = choose i prior.transcript e.digest e.memory
              · have eqMark : (⟨i,prior.transcript,e,b⟩ : Hit D A n) = h := by
                  simpa only [hit,ite_true,Option.some.injEq] using found
                have eqRow : q = p := by
                  simpa only [hit,ite_true,Option.some.injEq] using live
                subst h
                subst p
                have after := answer_transcript D n R prior.transcript e _ accepted
                exact ⟨selected,clock.trans (scheduled_some A n scheduledCopy).symm,honest,packet,hit,
                  ⟨[],by simpa only [List.append_nil] using after⟩⟩
              · simp [hit] at found
            | cons c tail => simp [accepted,scheduledCopy,selected] at found
        · simp [accepted,scheduledCopy,selected] at found

/-- At any clock, a supported live first-hit record has the actual branch
transcript as a prefix of the live sender's transcript. -/
theorem frozen_facts (tape : Tape A n) (j : ℕ) {s : Snapshot D A n}
    (hs : s ∈ (V19RecordedFirstHit.run D A n R choose tape j active).support)
    {h : Hit D A n} (found : s.firstHit = some h) {p : Row D} (live : s.row = some p) :
    Facts D A n R choose active tape h p := by
  induction j generalizing s p with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    cases found
  | succ j ih =>
    obtain ⟨old,prior,step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    rcases old with ⟨_ | q,_ | mark⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp step
      cases live
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp step
      cases live
    · obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp step
      have pendingRow : some q ∈ ((pruned D A n R choose tape active).run j).support := by
        rw [← pending_law D A n R choose tape j active]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨some q,none⟩,prior,rfl⟩
      obtain ⟨clock,replies,_⟩ := V19PendingPrefix.supported D A n R choose active tape j pendingRow
      exact search_facts D A n R choose active tape j q out clock replies found live
    · obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp step
      change some mark = some h at found
      obtain rfl := Option.some.inj found
      have previous := ih prior rfl rfl
      rcases out with _ | ⟨m,c,ρ⟩
      · cases live
      · change answer D n R q.transcript ⟨m,c,ρ,mark.emission.memory⟩ (wire A n R tape q.transcript m) = some p at live
        have next := answer_transcript D n R q.transcript _ _ live
        obtain ⟨tail,extendsWire⟩ := previous.extendsWire
        refine ⟨previous.activeCopy,previous.clock,previous.honest,previous.reply,previous.selected,?_⟩
        exact ⟨tail++[(m,wire A n R tape q.transcript m)],by rw [next,extendsWire,List.append_assoc]⟩

/-- Full unconditional terminal support carries the same physical mark facts. -/
theorem full_facts {tape : Tape A n} {s : Snapshot D A n}
    (hs : (tape,s) ∈ (V19MarkedDraw.full D A n R choose active).support)
    {h : Hit D A n} (found : s.firstHit = some h) {p : Row D} (live : s.row = some p) :
    Facts D A n R choose active tape h p := by
  obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
  obtain ⟨prior,supported,pair⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  exact frozen_facts D A n R choose active _ _ supported found live

variable {D A n R choose active} {tape : Tape A n} {h : Hit D A n} {p : Row D}

/-- The observed digest/branch packet survives unchanged in the final wire. -/
theorem Facts.packet (facts : Facts D A n R choose active tape h p) :
    p.transcript[answerAt A n h.copy]? = some (h.emission.digest,[h.branch]) := by
  obtain ⟨tail,wire⟩ := facts.extendsWire
  rw [wire, List.append_assoc, ← facts.clock, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem header_packet {H : HonestOpening.Primitives} {input r₁ : ℕ} (S : CopySetup H input)
    {t : Transcript} {head : CopySetup.Header input S.keyWidth}
    (parsed : S.parseHeader (r₁ := r₁) t = some head) :
    t[r₁+1]? = some (head.hash,[head.second]) := by
  unfold CopySetup.parseHeader at parsed
  split at parsed
  · rename_i m k y b tail eq
    cases hm : InteractiveHashing.decodeBits (input+1) m with
    | none => simp [hm] at parsed
    | some mask =>
      cases hk : InteractiveHashing.decodeBits S.keyWidth k with
      | none => simp [hm,hk] at parsed
      | some key =>
        by_cases size : y.length = S.outputWidth
        · simp [hm,hk,size] at parsed
          subst head
          rw [← List.getElem?_drop (xs := t) (i := r₁)]
          simp [eq]
        · simp [hm,hk,size] at parsed
  · contradiction

/-- Any final decoded header for the marked copy reports the same digest
and branch as the original physical first hit. -/
theorem Facts.header (facts : Facts D A n R choose active tape h p)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript h.copy) = some head) :
    head.hash = h.emission.digest ∧ head.second = h.branch := by
  let off := h.copy.val*A.copies.span n
  let j := A.firstRounds n+1
  have fits : j < A.copies.span n := by
    change A.firstRounds n+1 < A.firstRounds n+3+A.secondRounds n+1
    omega
  have clock : off+j = answerAt A n h.copy := by
    simp only [off,j,answerAt,V19PreKeyExecution.boundary,Nat.add_assoc]
  have packet := header_packet (A.setup n) parsed
  change ((p.transcript.drop off).take (A.copies.span n))[j]? = _ at packet
  rw [List.getElem?_take,ite_eq_left fits,List.getElem?_drop,clock,facts.packet] at packet
  obtain ⟨digest,branch⟩ := Prod.mk.inj (Option.some.inj packet.symm)
  exact ⟨digest,(List.cons.inj branch).1⟩

section Fair

variable {F : NativeTargetHash.Family} {W : ℕ}
  (slots : D.Memory → Fin (A.copies.count n) → V19RecordedRun.Slots F n W)
  (i : Fin (A.copies.count n))

/-- A live row read from the actual aggregate still has the original mark
and its saved list. The tape and physical sender state are the same row. -/
theorem fair_live {saved : V19RecordedRun.Slots F n W} {q : V19FirstHitContinuation.Native (C := C) A n R}
    (hs : (saved,tape,some q) ∈ (V19MarkedDraw.fair D A n R choose active slots i).support) :
    ∃ (h : Hit D A n) (p : Row D), h.copy = i ∧ saved = slots h.emission.memory i ∧
      q = ⟨tape,p.transcript,p.control,p.state⟩ ∧ Facts D A n R choose active tape h p := by
  rw [V19MarkedDraw.fair_eq_map] at hs
  obtain ⟨⟨t,s⟩,support,mapped⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  have tapeEq : t = tape := (V19MarkedDraw.read_tape D A n R slots i t s).symm.trans
    (congrArg (fun u => u.2.1) mapped)
  subst t
  cases first : s.firstHit with
  | none =>
    simp [V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,atCopy,first] at mapped
  | some mark =>
    by_cases copy : mark.copy = i
    · cases live : s.row with
      | none =>
        simp [V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,atCopy,first,Option.filter,copy,
          senderPosition,live] at mapped
      | some p =>
        have eq : slots mark.emission.memory i = saved ∧
            (⟨tape,p.transcript,p.control,p.state⟩ : V19FirstHitContinuation.Native (C := C) A n R) = q := by
          simpa [V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,atCopy,first,Option.filter,copy,
            senderPosition,live] using mapped
        exact ⟨mark,p,copy,eq.1.symm,eq.2.symm,
          full_facts D A n R choose active support first live⟩
    · simp [V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,atCopy,first,Option.filter,copy] at mapped

end Fair

section Scheduled

open V19PublicKey
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := V19Grid.schedule I.wire f

/-- With the actual list-based predicate, the mark is exactly the matching
first branch or unmatched second branch, using the original saved list. -/
theorem scheduled_cases {W : ℕ} (readMemory : D.Memory → V19ScheduledRecorder.Lists F (S I f) n W)
    {active : Active (S I f) n} {tape : Tape (S I f) n} {h : Hit D (S I f) n}
    (normal : (S I f).normal n = true)
    (facts : Facts D (S I f) n R (fun i t m s => V19ScheduledRecorder.choose I f n i t m (readMemory s))
      active tape h p) :
    h.branch = ((S I f).setup n).branch ((S I f).copies.receiverTape n tape h.copy) ∧
      ((h.branch = false ∧ V19RecordedCollision.hit I f n h.copy (readMemory h.emission.memory h.copy) tape h.emission.digest) ∨
       (h.branch = true ∧ ¬ V19RecordedCollision.hit I f n h.copy (readMemory h.emission.memory h.copy) tape h.emission.digest)) := by
  have hit := V19ScheduledRecorder.choose_at_answer I f n R normal h.copy facts.honest facts.clock
    h.emission.digest (readMemory h.emission.memory) h.branch facts.reply
  exact ⟨hit.1,hit.2.mp facts.selected⟩

/-- The two terminal header sectors of a supported fair draw satisfy the
original list conditions from the actual first-hit mark. -/
theorem fair_sectors {W : ℕ} (readMemory : D.Memory → V19ScheduledRecorder.Lists F (S I f) n W)
    (active : Active (S I f) n) (normal : (S I f).normal n = true)
    (i : Fin ((S I f).copies.count n)) {saved : V19RecordedRun.Slots F n W} {r : Tape (S I f) n}
    {q : V19FirstHitContinuation.Native (C := C) (S I f) n R}
    (hs : (saved,r,some q) ∈ (V19MarkedDraw.fair D (S I f) n R
      (fun j t m s => V19ScheduledRecorder.choose I f n j t m (readMemory s)) active readMemory i).support) :
    q.tape = r ∧ V19SenderKey.Answered (R.protocol (S I f).copies.protocol) n r q.transcript ∧
      ∀ head, ((S I f).setup n).parseHeader (r₁ := (S I f).firstRounds n)
        ((S I f).copies.readCopy n q.transcript i) = some head →
        (head.second = false → V19RecordedCollision.hit I f n i saved r head.hash) ∧
        (head.second = true → ¬ V19RecordedCollision.hit I f n i saved r head.hash) := by
  have answered := V19MarkedDraw.fair_answered D (S I f) n R _ active readMemory i hs
  obtain ⟨h,row,copy,lists,native,facts⟩ := fair_live readMemory i hs
  refine ⟨answered.1,answered.2,?_⟩
  intro head parsed
  have agrees := facts.header (by simpa only [copy, native] using parsed)
  have cases := (scheduled_cases I f readMemory normal facts).2
  rw [← agrees.1, ← agrees.2, copy, ← lists] at cases
  rcases cases with first | second
  · exact ⟨fun _ => first.2,fun branch => (Bool.false_ne_true (first.1.symm.trans branch)).elim⟩
  · exact ⟨fun branch => (Bool.false_ne_true (branch.symm.trans second.1)).elim,fun _ => second.2⟩

end Scheduled

section Verified

/-- A globally accepted opening has a decoded header in one of the two
sectors; branch one also contains the seed and mask read by its parser. -/
theorem parse_of_verified (i : Fin (A.copies.count n)) (normal : A.normal n = true)
    (q : V19FirstHitContinuation.Native (C := C) A n R) {b : Bool} {w : Message}
    (valid : (R.protocol A.copies.protocol).verify n q.transcript b w = true) :
    (V19SenderCollision.parse A R C n i q).isSome = true ∨ (V19SecondReadout.parse A R C n i q).isSome = true := by
  have raw : A.copies.protocol.verify n q.transcript b w = true := (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨word,copy,_,decoded,_,_⟩ := A.copies.verified_copy n normal q.transcript b w raw i
  let T := A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2
  let wire := A.copies.readCopy n q.transcript i
  change ((A.setup n).copyCode T).decode wire word = some copy at decoded
  cases copy with
  | branch1 =>
    obtain ⟨head,seed,header,branch,_,_,mask,_,_,_⟩ := (A.setup n).decoded_branch1 T decoded
    dsimp only [wire] at header mask
    left
    simp only [V19SenderCollision.parse,dite_eq_left normal]
    split
    · rename_i missing
      rw [header] at missing
      contradiction
    · rename_i got eq
      have same : got = head := Option.some.inj (eq.symm.trans header)
      subst got
      rw [dite_eq_left branch]
      split
      · rename_i missing
        rw [mask] at missing
        contradiction
      · rfl
  | branch2 =>
    obtain ⟨⟨first,seen,_⟩,_⟩ := (A.setup n).decoded_branch2 T decoded
    obtain ⟨head,header,branch,_⟩ := (A.setup n).recordedFirst_fields T seen
    dsimp only [wire] at header
    right
    simp only [V19SecondReadout.parse,dite_eq_left normal]
    split
    · rename_i missing
      rw [header] at missing
      contradiction
    · rename_i got eq
      have same : got = head := Option.some.inj (eq.symm.trans header)
      subst got
      rw [dite_eq_left branch]
      rfl

/-- A nonzero verified opening state forces one of the actual sector
parsers to succeed, since at least one verification basis word is accepted. -/
theorem parse_of_verified_state (i : Fin (A.copies.count n)) (normal : A.normal n = true)
    (q : V19FirstHitContinuation.Native (C := C) A n R)
    (nonzero : (localTest C (R.protocol A.copies.protocol) n q).challengeState
        (R.protocol A.copies.protocol) n false ≠ 0) :
    (V19SenderCollision.parse A R C n i q).isSome = true ∨ (V19SecondReadout.parse A R C n i q).isSome = true := by
  by_contra neither
  apply nonzero
  let test := localTest C (R.protocol A.copies.protocol) n q
  have bad (a : Fin test.dim) : (R.protocol A.copies.protocol).verify n q.transcript (test.bit a) (test.witness a) = false := by
    apply Bool.eq_false_iff.mpr
    intro accept
    exact neither (parse_of_verified i normal q accept)
  ext a b : 1
  have fails := bad a
  change (test.challengeState (R.protocol A.copies.protocol) n false) a b = _
  simp [OpeningTest.challengeState, show (R.protocol A.copies.protocol).verify n (test.transcript a)
    (test.bit a) (test.witness a) = false from fails]

end Verified

end
end OwfCommit.V19MarkedHeader
