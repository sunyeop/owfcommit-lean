import OwfCommit.Binding.SecondPhase.SecondCoinLaw
import OwfCommit.Trees.SubtreeTupleLaw

/-! Execute the selected copy's actual second-phase interval on its original row tape. -/
namespace OwfCommit.SecondJobInterval
open PublicHashKey NativeSenderOpening PrivateStopping KeyInjection SecondJobReplies ParentCountingLaw
open scoped Classical
open private OwfCommit.GuardedJobIH.bind_supported from OwfCommit.Binding.GuardedJobIH
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n)) {C : Circuit} (D : Recording C) (R : PublicStop.Rule)
private abbrev j := SecondJobReplies.start K f n i

/-- Every prefix of the selected second phase uses the same receiver tape and
keeps the same measured sender row, including any abort. -/
theorem interval_prefix (tape : Tape (A K f) n) (p : Option (Row D))
    (entered : ∀ x, p = some x → x.transcript.length = j K f n i ∧ acknowledged K f n i x.transcript = true)
    (k : ℕ) (early : k ≤ (A K f).secondRounds n) :
    OrderedSuffix.interval (A K f) n D R tape (j K f n i) p k =
      drive D R n (j K f n i) ((words K f n normal i tape).take k) p := by
  let start := j K f n i
  let full := words K f n normal i tape
  change OrderedSuffix.interval _ n D R tape start p k = drive D R n start (full.take k) p
  have length : full.length = (A K f).secondRounds n := words_length K f n normal i tape
  induction k with
  | zero => rfl
  | succ k ih =>
    have within : k < full.length := by omega
    have seenLength : (full.take k).length = k := List.length_take_of_le within.le
    rw [OrderedSuffix.interval,ih (by omega),List.take_succ_eq_append_getElem within,drive_append,seenLength]
    apply OwfCommit.GuardedJobIH.bind_supported
    intro q live
    rcases q with _ | q
    · simp [OrderedSuffix.ordinary,drive,step]
    · obtain ⟨orig,tail,src,hist,_,len⟩ := SubtreeTupleLaw.drive_extension D R n _ _ live
      obtain ⟨atStart,ack⟩ := entered orig src
      change orig.transcript.length = start at atStart
      have time : q.transcript.length = start+k := by rw [hist,List.length_append,atStart,len,seenLength]
      have taken : q.transcript.take start = orig.transcript := by
        rw [hist,List.take_append_of_le_length (by omega),← atStart,List.take_length]
      have ok : acknowledged K f n i q.transcript = true := by
        rw [← acknowledged_atCut K f n i q.transcript]
        exact taken ▸ ack
      have fixed (m : Message) : wire (A K f) n R tape q.transcript m =
          if R.valid n q.transcript && R.senderOK n q.transcript m then full[k] else [] := by
        have late : j K f n i ≤ q.transcript.length := by change start ≤ _; omega
        have stop : q.transcript.length < j K f n i+(A K f).secondRounds n := by change _ < start+_; omega
        rw [reply_word_acked K f n normal i R tape q.transcript m late stop ok]
        change (if _ then full[q.transcript.length-start]?.getD [] else []) = _
        rw [time,Nat.add_sub_cancel_left,List.getElem?_eq_getElem within]
        rfl
      simp only [drive,PMF.bind_pure,OrderedSuffix.ordinary,step]
      apply congrArg (PMF.map · ((C.send (start+k) q.transcript q.control).run q.state))
      funext out
      rcases out with _ | ⟨m,c,s⟩
      · rfl
      · dsimp only
        rw [fixed]

theorem interval_fixed (tape : Tape (A K f) n) (p : Option (Row D))
    (entered : ∀ x, p = some x → x.transcript.length = j K f n i ∧ acknowledged K f n i x.transcript = true) :
    OrderedSuffix.interval (A K f) n D R tape (j K f n i) p ((A K f).secondRounds n) =
      drive D R n (j K f n i) (words K f n normal i tape) p := by
  rw [interval_prefix K f n normal i D R tape p entered _ le_rfl, ← words_length K f n normal i tape,
    List.take_length]

/-- Conditional on the accepted first opening and its measured state,
integrate the original second receiver block, with key and later copies fixed. -/
theorem native_jobs_eq {dim : ℕ → ℕ} {G : NativeTargetHash.Family} (I : Index G) (g : FunctionFamily dim)
    (i : Fin ((ProtocolGrid.schedule I.wire g).copies.count n))
    (normal : (ProtocolGrid.schedule I.wire g).normal n = true) (key : Index.Keys G n)
    (later : ResampledTrial.LaterTape I g n i)
    (p : Option (Row D)) (entered : ∀ x, p = some x → x.transcript.length = j I.wire g n i ∧
      acknowledged I.wire g n i x.transcript = true) :
    ((PMF.uniformOfFintype (ResampledTrial.SecondTape I g n i normal)).bind fun (second : ResampledTrial.SecondTape I g n i normal) =>
      OrderedSuffix.interval (A I.wire g) n D R (ResampledTrial.keyTape I g n i normal key second later)
        (j I.wire g n i) p ((A I.wire g).secondRounds n)) =
      freshJobs D R n (NativeTape.Reader.secondOrder (SourceCompletion.shape I.wire g n normal i)) (j I.wire g n i) p := by
  simp only [interval_fixed I.wire g n normal i D R _ p entered]
  rw [← freshJobs_eq,← SecondCoinLaw.words_law I g n normal i key later,PMF.bind_map]
  rfl

end
end OwfCommit.SecondJobInterval
