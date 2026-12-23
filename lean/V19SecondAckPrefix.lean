import V19ResampledTrial

/-! The accepted first opening and its quantum posterior are fixed before
the selected copy uses any second-phase receiver coins. -/
namespace OwfCommit.V19SecondAckPrefix

open NativeSenderOpening ProverInstruments PrefixExecution TwoPhaseCommitment
open V19KeyInjection V19BranchExecution V19PublicKey V19FutureTape
open V19PrivateStopping V19OrderedArrival V19FirstHitContinuation V19ResampledTrial
open scoped Classical
noncomputable section

section Reply

private theorem copy_reply_eq {H input r₁ r₂ sender receiver : _}
    (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)
    (x y : Bits (S.receiverCoins receiver)) (key : S.key x = S.key y) (branch : S.branch x = S.branch y)
    (t : Transcript) (m : Message) (after : r₁ ≤ t.length) (before : t.length < r₁+3) :
    S.replyWire T x t m = S.replyWire T y t m := by
  have slot : t.length-r₁ = 0 ∨ t.length-r₁ = 1 ∨ t.length-r₁ = 2 := by omega
  rcases slot with zero | one | two
  · simp [CopySetup.replyWire,Nat.not_lt_of_ge after,zero,key]
  · simp [CopySetup.replyWire,Nat.not_lt_of_ge after,one,branch]
  · simp [CopySetup.replyWire,Nat.not_lt_of_ge after,two]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true)
private abbrev A := V19Grid.schedule K f
variable (i : Fin ((A K f).copies.count n)) (R : PublicStop.Rule)
private abbrev width := firstWidth K f n normal i
private abbrev fit := firstWidth_le K f n normal i
private abbrev cut := V19PreKeyExecution.boundary (A K f) n i

/-- The number of completed exchanges immediately after the receiver's
first-opening acknowledgment in this copy. -/
def secondStart : ℕ := cut K f n i + 3

/-- The receiver uses just spent coins, the already fixed key and branch,
and the current sender packet through the first-opening acknowledgment. -/
theorem reply_before_second (b : Bool) (past : Past (A K f) n i (width K f n normal i))
    (key : Bits ((A K f).setup n).keyWidth)
    (x y : Bits ((A K f).treeReceiver n - width K f n normal i))
    (later other : Later (A K f) n i → Bits ((A K f).copies.receiverWidth n))
    (t : Transcript) (m : Message) (early : t.length < secondStart K f n i) :
    wire (A K f) n R (join (A K f) n i (fit K f n normal i) b past ((key,x),later)) t m =
      wire (A K f) n R (join (A K f) n i (fit K f n normal i) b past ((key,y),other)) t m := by
  by_cases before : t.length < cut K f n i
  · exact V19FutureTape.reply_before (A K f) n i R (fit K f n normal i) normal
      (selected_first_reply K f n normal i) b b past ((key,x),later) ((key,y),other) t before m
  let T := A K f
  let offset := i.val * T.copies.span n
  let pre := t.take offset
  let localWire := t.drop offset
  let left := join T n i (fit K f n normal i) b past ((key,x),later)
  let right := join T n i (fit K f n normal i) b past ((key,y),other)
  have pastCut : offset + T.firstRounds n ≤ t.length := Nat.le_of_not_lt before
  have untilAck : t.length < offset + T.firstRounds n + 3 := early
  have offset_le : offset ≤ t.length := by omega
  have start : pre.length = offset := by rw [List.length_take,Nat.min_eq_left offset_le]
  have localLength : localWire.length = t.length-offset := List.length_drop
  have low : T.firstRounds n ≤ localWire.length := by omega
  have high : localWire.length < T.firstRounds n+3 := by omega
  have room : localWire.length < T.copies.span n := by
    change localWire.length < T.firstRounds n+3+T.secondRounds n+1
    omega
  have split : pre ++ localWire = t := List.take_append_drop offset t
  have localReply : T.copies.protocol.reply n left t m = T.copies.protocol.reply n right t m := by
    rw [← split,T.copies.reply_at_copy n normal left i pre localWire start room m,
      T.copies.reply_at_copy n normal right i pre localWire start room m]
    apply copy_reply_eq _ _ _ _ _ _ localWire m low high
    · exact (join_selected T n i (fit K f n normal i) b past ((key,x),later)).1.trans
        (join_selected T n i (fit K f n normal i) b past ((key,y),other)).1.symm
    · exact (join_selected T n i (fit K f n normal i) b past ((key,x),later)).2.1.trans
        (join_selected T n i (fit K f n normal i) b past ((key,y),other)).2.1.symm
  change (if R.valid n t && R.senderOK n t m then T.copies.protocol.reply n left t m else []) =
    (if R.valid n t && R.senderOK n t m then T.copies.protocol.reply n right t m else [])
  rw [localReply]

end Reply

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
variable (i : Fin ((A I.wire f).copies.count n)) (normal : (A I.wire f).normal n = true)
private abbrev S := A I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev openAt := answerAt (S I f) n i + 1

omit normal in
private def afterDigest (tape : Tape (S I f) n) (saved : Option (Saved D)) : PMF (Option (Row D)) :=
  match complete D (S I f) n R tape saved with
  | none => PMF.pure none
  | some p => (emit D (answerAt (S I f) n i) p).map fun out =>
      out.bind fun e => answer D n R p.transcript e (wire (S I f) n R tape p.transcript e.digest)

omit normal in
private def sendFirstOpening (tape : Tape (S I f) n) : Option (Row D) → PMF (Option (Row D))
  | none => PMF.pure none
  | some p => ((C.send (openAt I f n i) p.transcript p.control).run p.state).map fun out =>
      out.bind fun (m,c,ρ) => answer D n R p.transcript ⟨m,c,ρ,p.memory⟩ (wire (S I f) n R tape p.transcript m)

omit normal in
/-- Resume the saved mask, send the digest, and execute the original sender
through the first opening and its acknowledgment. Aborts keep their mass. -/
def acknowledge (tape : Tape (S I f) n) (saved : Option (Saved D)) : PMF (Option (Row D)) :=
  (afterDigest I f D R n i tape saved).bind (sendFirstOpening I f D R n i tape)

omit normal in
private theorem answer_length {t : Transcript} {e : Emission D} {r : Message} {q : Row D}
    (live : answer D n R t e r = some q) : q.transcript.length = t.length+1 := by
  let nextWire := t ++ [(e.digest,r)]
  change (if R.valid n nextWire = true then some (⟨nextWire,e.control,e.state,e.memory⟩ : Row D) else none) = some q at live
  by_cases accepted : R.valid n nextWire = true
  · rw [ite_eq_left accepted] at live
    obtain rfl := Option.some.inj live
    unfold nextWire
    simp
  · rw [ite_eq_right accepted] at live
    contradiction

omit normal in
private theorem complete_length {tape : Tape (S I f) n} {m : Saved D} {q : Row D}
    (live : complete D (S I f) n R tape (some m) = some q) : q.transcript.length = m.transcript.length+1 :=
  answer_length D R n live

omit normal in
private theorem digest_length {tape : Tape (S I f) n} {m : Saved D} {q : Row D}
    (live : some q ∈ (afterDigest I f D R n i tape (some m)).support) :
    q.transcript.length = m.transcript.length+2 := by
  unfold afterDigest at live
  cases ready : complete D (S I f) n R tape (some m) with
  | none => simp [ready] at live
  | some p =>
    rw [ready] at live
    obtain ⟨out,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp live
    cases out with
    | none => cases same
    | some e =>
      simpa [complete_length I f D R n ready,Nat.add_assoc] using
        answer_length D R n (show answer D n R p.transcript e (wire (S I f) n R tape p.transcript e.digest) =
          some q from same)

omit normal in
theorem acknowledge_clock {tape : Tape (S I f) n} {saved : Option (Saved D)} {q : Row D}
    (atClock : ∀ m, saved = some m → m.transcript.length = cut I.wire f n i)
    (live : some q ∈ (acknowledge I f D R n i tape saved).support) :
    q.transcript.length = secondStart I.wire f n i := by
  unfold acknowledge at live
  obtain ⟨o,reached,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  cases o with
  | none => simp [sendFirstOpening] at rest
  | some p =>
    cases saved with
    | none => simp [afterDigest,complete] at reached
    | some m =>
      have length := digest_length I f D R n i reached
      obtain ⟨out,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
      rcases out with _ | ⟨word,control,ρ⟩
      · cases same
      · have clock := answer_length D R n (show answer D n R p.transcript ⟨word,control,ρ,p.memory⟩
          (wire (S I f) n R tape p.transcript word) = some q from same)
        rw [clock,length,atClock m rfl,secondStart]

omit normal in
private theorem digest_congr (m : Saved D) (atClock : m.transcript.length = cut I.wire f n i)
    (x y : Tape (S I f) n)
    (replies : ∀ t, t.length < secondStart I.wire f n i → ∀ w,
      wire (S I f) n R x t w = wire (S I f) n R y t w) :
    afterDigest I f D R n i x (some m) = afterDigest I f D R n i y (some m) := by
  have first : complete D (S I f) n R x (some m) = complete D (S I f) n R y (some m) := by
    change answer D n R m.transcript m.emission (wire (S I f) n R x m.transcript m.emission.digest) =
      answer D n R m.transcript m.emission (wire (S I f) n R y m.transcript m.emission.digest)
    rw [replies m.transcript (by rw [atClock,secondStart]; omega)]
  unfold afterDigest
  rw [← first]
  cases ready : complete D (S I f) n R x (some m) with
  | none => rfl
  | some p =>
    have loc := complete_length I f D R n ready
    have before : p.transcript.length < secondStart I.wire f n i := by rw [loc,atClock,secondStart]; omega
    simp_rw [replies p.transcript before]

omit normal in
theorem acknowledge_congr (saved : Option (Saved D))
    (atClock : ∀ m, saved = some m → m.transcript.length = cut I.wire f n i)
    (x y : Tape (S I f) n)
    (replies : ∀ t, t.length < secondStart I.wire f n i → ∀ w,
      wire (S I f) n R x t w = wire (S I f) n R y t w) :
    acknowledge I f D R n i x saved = acknowledge I f D R n i y saved := by
  cases saved with
  | none => simp [acknowledge,afterDigest,complete,sendFirstOpening]
  | some m =>
    have clock := atClock m rfl
    unfold acknowledge
    rw [← digest_congr I f D R n i m clock x y replies,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
    congr 1
    funext o reached
    cases o with
    | none => rfl
    | some p =>
      have loc := digest_length I f D R n i reached
      have before : p.transcript.length < secondStart I.wire f n i := by rw [loc,clock,secondStart]; omega
      unfold sendFirstOpening
      simp_rw [replies p.transcript before]

/-- At a forced branch-two trial and a fixed external key, any two second
blocks produce the same exact law through the first opening ACK. Later
copies' tapes may differ too. -/
theorem acknowledge_eq (key : Index.Keys F n) (x y : SecondTape I f n i normal)
    (later other : LaterTape I f n i) (saved : Option (Saved D))
    (atClock : ∀ m, saved = some m → m.transcript.length = cut I.wire f n i) :
    acknowledge I f D R n i (keyTape I f n i normal key x later) saved =
      acknowledge I f D R n i (keyTape I f n i normal key y other) saved := by
  apply acknowledge_congr I f D R n i saved atClock
  intro t early w
  exact reply_before_second I.wire f n normal i R true (blankPast I f n i normal)
    (V19KeyInjection.send I f n key) x y later other t w early

/-- A fresh second-phase block can be drawn after the first ACK, jointly
with any continuation on that exact sender posterior. -/
theorem delay_second {X : Type} (key : Index.Keys F n) (later : LaterTape I f n i)
    (saved : Option (Saved D)) (atClock : ∀ m, saved = some m → m.transcript.length = cut I.wire f n i)
    (finish : SecondTape I f n i normal → Option (Row D) → PMF X) :
    ((PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
      (acknowledge I f D R n i (keyTape I f n i normal key second later) saved).bind (finish second)) =
    (acknowledge I f D R n i (keyTape I f n i normal key (fun _ => false) later) saved).bind fun q =>
      (PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second => finish second q := by
  simp_rw [acknowledge_eq I f D R n i normal key _ (fun _ => false) later later saved atClock]
  exact PMF.bind_comm _ _ _

/-- Reattach the chosen native receiver tape to the retained sender row. -/
def nativePosition (tape : Tape (S I f) n) (p : Option (Row D)) : Option (Native (C := C) (S I f) n R) :=
  p.map fun q => ⟨tape,q.transcript,q.control,q.state⟩

private theorem opening_step (tape : Tape (S I f) n) (p : Option (Row D)) :
    (sendFirstOpening I f D R n i tape p).map (nativePosition I f D R n tape) =
      (process C (P I f R) n (R.valid n)).advance (openAt I f n i) (nativePosition I f D R n tape p) := by
  cases p with
  | none => simp [sendFirstOpening,nativePosition,Process.advance,PMF.pure_map]
  | some p =>
    simp only [sendFirstOpening,nativePosition,Option.map_some,Process.advance,process,PMF.map_comp]
    apply congrArg (fun g => ((C.send (openAt I f n i) p.transcript p.control).run p.state).map g)
    funext out
    rcases out with _ | ⟨word,control,ρ⟩
    · rfl
    · let t := p.transcript ++ [(word,wire (S I f) n R tape p.transcript word)]
      change (if R.valid n t then some (⟨t,control,ρ,p.memory⟩ : Row D) else none).map
        (fun q => (⟨tape,q.transcript,q.control,q.state⟩ : Native (C := C) (S I f) n R)) =
          (if R.valid n t then some ⟨tape,t,control,ρ⟩ else none)
      by_cases good : R.valid n t = true <;> simp [good]

private theorem dead_suffix (j k : ℕ) :
    suffix (C := C) (S I f) n R j none k = PMF.pure none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [suffix,ih,Process.advance]

include normal in
/-- The actual unfiltered trial factors at this ACK. The last mask, later
copies and terminal read can all remain in the original suffix. -/
theorem unfilteredTerminal_eq (tape : Tape (S I f) n) (saved : Option (Saved D)) :
    V19OrderedFresh.unfilteredTerminal I f D R n i tape saved =
      (acknowledge I f D R n i tape saved).bind fun p =>
        suffix (S I f) n R (secondStart I.wire f n i) (nativePosition I f D R n tape p)
          ((P I f R).rounds n-secondStart I.wire f n i) := by
  let copies := (S I f).copies
  have rounds : (P I f R).rounds n = copies.count n * copies.span n := by
    change (if (S I f).normal n then copies.count n*copies.span n else 1) = _
    simp [normal]
  have j : secondStart I.wire f n i = openAt I f n i+1 := rfl
  have low : openAt I f n i < (P I f R).rounds n := by
    have blocks : (i.val+1)*copies.span n ≤ copies.count n*copies.span n :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul,one_mul] at blocks
    rw [rounds]
    change i.val*copies.span n+(S I f).firstRounds n+1+1 < copies.count n*copies.span n
    have span : copies.span n = (S I f).firstRounds n+3+(S I f).secondRounds n+1 := rfl
    omega
  have length : (P I f R).rounds n-openAt I f n i = ((P I f R).rounds n-secondStart I.wire f n i)+1 := by
    omega
  unfold V19OrderedFresh.unfilteredTerminal acknowledge afterDigest
  cases ready : complete D (S I f) n R tape saved with
  | none => simp [sendFirstOpening,nativePosition,dead_suffix I f R n]
  | some p =>
    rw [PMF.bind_bind,PMF.bind_map]
    apply congrArg (PMF.bind (emit D (answerAt (S I f) n i) p))
    funext out
    change suffix (S I f) n R (openAt I f n i) (V19RecordingTransfer.unfilteredPosition D (S I f) n R tape p out)
      ((P I f R).rounds n-openAt I f n i) = _
    rw [length,V19RecordingTransfer.suffix_first,j]
    have entry : V19RecordingTransfer.unfilteredPosition D (S I f) n R tape p out =
        nativePosition I f D R n tape
          (out.bind fun e => answer D n R p.transcript e (wire (S I f) n R tape p.transcript e.digest)) := by
      cases out <;> rfl
    rw [entry,← opening_step I f D R n i,PMF.bind_map]
    rfl

end Native

end
end OwfCommit.V19SecondAckPrefix
