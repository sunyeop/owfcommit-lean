import OwfCommit.Binding.SecondPhase.SecondRootCount
import OwfCommit.Binding.SecondPhase.SecondPublicEvent

/-! The all-support bound at the actual acknowledged first opening. -/
namespace OwfCommit.SecondAllSupport
open NativeHonestTree NativeTape.Reader NativeSenderOpening PrivateStopping PublicHashKey
open CausalIH ParentCountingLaw SecondTreeSlices SecondJobReplies SecondPublicEvent
open ResampledTrial TwoPhaseCommitment
open scoped Classical ENNReal
open private OwfCommit.BranchExecution.digest_packet from OwfCommit.Protocol.BranchExecution
open private OwfCommit.SubtreeTupleLaw.expect_mono_support from OwfCommit.Trees.SubtreeTupleLaw
noncomputable section
variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
private abbrev A := ProtocolGrid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n)) {C : Circuit} (D : Recording C)
private abbrev R := ExchangeGrammar.rule I.wire f
private abbrev code := SecondReadout.Row.code (A := A I f) (n := n) (i := i)
private abbrev slack := TreeSourceExtraction.heavySlack n
private abbrev sh := SourceCompletion.shape I.wire f n normal i
private abbrev j := SecondJobReplies.start I.wire f n i
private abbrev E := SecondPublicEvent.event I f n normal i (slack n)

private theorem branch_packet {t : Transcript} {σ first}
    (parsed : recorded I.wire f n i t = some (σ,first)) :
    (t[SecondJobGuard.branchIndex I.wire f n i]?).map Prod.snd = some [true] := by
  obtain ⟨head,header,second,_⟩ := ((A I f).setup n).recordedFirst_fields (code I f n i) parsed
  have packet := OwfCommit.BranchExecution.digest_packet ((A I f).setup n) header
  let off := i.val*(A I f).copies.span n
  let a := (A I f).firstRounds n
  have within : a+1 < (A I f).copies.span n := by
    change a+1 < a+3+(A I f).secondRounds n+1
    omega
  change (((t.drop off).take ((A I f).copies.span n))[a+1]?) = some (head.hash,[head.second]) at packet
  rw [List.getElem?_take,ite_eq_left within,List.getElem?_drop,second] at packet
  change (t[off+(a+1)]?).map Prod.snd = _
  rw [packet]
  rfl

private abbrev μ (p : Row D) :=
  freshJobs D (R I f) n (secondOrder (sh I f n normal i)) (j I f n i) (some p)
private abbrev native (first : FirstTree) (o : Option (Row D)) : Bool :=
  decide (2 ≤ (o.elim ∅ (fun q => wordsAt I.wire f n normal i (slack n)
    (sh I f n normal i) [] first q.transcript)).card)

private theorem fixed_event {p q : Row D} (time : p.transcript.length = j I f n i)
    {σ first} (parsed : recorded I.wire f n i p.transcript = some (σ,first))
    (seen : some q ∈ (μ I f n normal i D p).support) :
    E I f n normal i q.transcript ↔ SecondThresholdEvent.badRoot I f n i normal (slack n)
      ((code I f n i).firstProof first) ∧
      native I f n normal i D ((code I f n i).firstProof first) (some q) = true := by
  obtain ⟨x,tail,prior,hist,_,_⟩ := SubtreeTupleLaw.freshJobs_extension D (R I f) n _ _ seen
  cases prior
  have prefixEq : q.transcript.take (j I f n i) = p.transcript := by
    rw [hist,List.take_append_of_le_length time.ge,← time,List.take_length]
  unfold E event
  rw [prefixEq,parsed]
  simp [native]
  intro _
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

/-- Original fresh receiver bits, with any key and all later copies fixed.
The transcript test has a unique first opening already at the ACK clock. -/
theorem event_at_ack (key : Index.Keys F n) (later : LaterTape I f n i) (p : Row D)
    (time : p.transcript.length = j I f n i) (ack : acknowledged I.wire f n i p.transcript = true) :
    ((((PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
      OrderedSuffix.interval (A I f) n D (R I f) (keyTape I f n i normal key second later)
        (j I f n i) (some p) ((A I f).secondRounds n)).map
          (fun o => o.elim false fun x => decide (E I f n normal i x.transcript))) true) ≤
        SecondRootCount.rate I.wire f n normal i := by
  have entered (x : Row D) (eq : some p = some x) := (Option.some.inj eq) ▸ And.intro time ack
  rw [SecondJobInterval.native_jobs_eq n D (R I f) I f i normal key later (some p) entered]
  change ((μ I f n normal i D p).map _ ) true ≤ _
  change (recorded I.wire f n i p.transcript).isSome = true at ack
  obtain ⟨⟨σ,first⟩,parsed⟩ := Option.isSome_iff_exists.mp ack
  let firstTree := (code I f n i).firstProof first
  rw [← expect_indicator]
  by_cases bad : SecondThresholdEvent.badRoot I f n i normal (slack n) firstTree
  · have branch := branch_packet I f n i parsed
    have bound := SecondRootCount.all_support I.wire f n normal i D firstTree bad (some p)
      (fun _ eq => (Option.some.inj eq) ▸ And.intro time branch)
    change ((μ I f n normal i D p).map (native I f n normal i D firstTree)) true ≤ _ at bound
    rw [← expect_indicator] at bound
    refine (OwfCommit.SubtreeTupleLaw.expect_mono_support _ ?_).trans bound
    intro o seen
    rcases o with _ | q
    · simp [native]
    · have iff := fixed_event I f n normal i D time parsed seen
      by_cases success : E I f n normal i q.transcript
      · simp [success,(iff.mp success).2,firstTree]
      · simp [success]
  · refine le_trans (b := 0) ?_ zero_le
    refine (OwfCommit.SubtreeTupleLaw.expect_mono_support (μ I f n normal i D p) (g := fun _ => 0) ?_).trans_eq (expect_const _ 0)
    intro o seen
    rcases o with _ | q
    · simp
    · have fail : ¬ E I f n normal i q.transcript := fun h =>
        bad ((fixed_event I f n normal i D time parsed seen).mp h).1
      simp [fail]

end
end OwfCommit.SecondAllSupport
