import OwfCommit.Binding.SecondPhase.SecondTreeSlices
import OwfCommit.Binding.SecondPhase.SecondJobReplies

/-! The root two-candidate event is fixed on the public wire before the
second mask. The first proof is the checked proof already read at the ACK. -/
namespace OwfCommit.SecondPublicEvent

open NativeSenderOpening NativeTape.Reader NativeTreeProtocol
open TwoPhaseCommitment PublicHashKey SecondThresholdEvent
open SecondTreeSlices
open scoped Classical

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)

private abbrev A := ProtocolGrid.schedule I.wire f

variable (i : Fin ((A I f).copies.count n)) (slack : ℕ)

private abbrev layout := SourceCompletion.shape I.wire f n normal i
private abbrev code := SecondReadout.Row.code (A := A I f) (n := n) (i := i)

/-- The clock immediately before sending the second mask. -/
def maskClock : ℕ := clockAt I.wire f n i (secondOrder (layout I f n normal i))

theorem maskClock_eq :
    maskClock I f n normal i = SecondJobReplies.start I.wire f n i + (A I f).secondRounds n := by
  have rounds : clock (secondOrder (layout I f n normal i)) = (A I f).secondRounds n :=
    (ExchangeGrammar.grammarAt I.wire f n ((ProtocolGrid.normal_iff I.wire f n).mp normal)
      ((A I f).copies.pair n i).1 ((A I f).copies.pair n i).2).1.2
  unfold maskClock
  rw [← rounds]
  exact clockAt_append I.wire f n i [] (secondOrder (layout I f n normal i))

/-- One exchange remains in this copy at the second-mask clock. -/
theorem maskClock_succ :
    maskClock I f n normal i + 1 = i.val * (A I f).copies.span n + (A I f).copies.span n := by
  rw [maskClock_eq]
  change i.val * (A I f).copies.span n + (A I f).firstRounds n + 3 + (A I f).secondRounds n + 1 =
    i.val * (A I f).copies.span n + ((A I f).firstRounds n + 3 + (A I f).secondRounds n + 1)
  omega

/-- At the public ACK, use the unique accepted first proof. On the completed
second wire, test whether its bad-root set admits two candidates. -/
def event (t : Transcript) : Prop :=
  ∃ σ first,
    SecondJobReplies.recorded I.wire f n i (t.take (SecondJobReplies.start I.wire f n i)) =
      some (σ,first) ∧
    badRoot I f n i normal slack ((code I f n i).firstProof first) ∧
    2 ≤ (wordsAt I.wire f n normal i slack (layout I f n normal i) []
      ((code I f n i).firstProof first) t).card

/-- Appending the second mask or any later continuation leaves the event
unchanged once the scheduled second-phase jobs have finished. -/
theorem event_append (past tail : Transcript) (completed : maskClock I f n normal i ≤ past.length) :
    event I f n normal i slack (past ++ tail) ↔ event I f n normal i slack past := by
  have ready : SecondJobReplies.start I.wire f n i ≤ past.length := by
    rw [maskClock_eq] at completed
    omega
  have lists (first : FirstTree) :
      wordsAt I.wire f n normal i slack (layout I f n normal i) [] first (past ++ tail) =
      wordsAt I.wire f n normal i slack (layout I f n normal i) [] first past :=
    wordsAt_append I.wire f n normal i slack _ [] first _ [] (List.append_nil _).symm
      (fun _ belongs => belongs) past tail completed
  unfold event
  simp only [List.take_append_of_le_length ready,lists]

/-- Only the public wire through the second-phase root job enters this event. -/
theorem event_atMask (t : Transcript) :
    event I f n normal i slack (t.take (maskClock I f n normal i)) ↔ event I f n normal i slack t := by
  by_cases h : maskClock I f n normal i ≤ t.length
  · have clock : maskClock I f n normal i ≤ (t.take (maskClock I f n normal i)).length := by
      simp [List.length_take,Nat.min_eq_left h]
    have same := event_append I f n normal i slack (t.take (maskClock I f n normal i))
      (t.drop (maskClock I f n normal i)) clock
    rw [List.take_append_drop] at same
    exact same.symm
  · rw [List.take_of_length_le (Nat.le_of_not_ge h)]

/-- The actual checked reflected pair uses the same first proof as the
public ACK and witnesses the pre-mask event on its own prefix. -/
theorem badPair_atMask {C : Circuit} {R : PublicStop.Rule} {q : SampledWitness.Report C (F.width n)}
    (pair : BadPair I f R n i normal slack q) :
    maskClock I f n normal i ≤ q.transcript.length ∧
      event I f n normal i slack (q.transcript.take (maskClock I f n normal i)) := by
  obtain ⟨σ,first,recorded,size,bad,two⟩ :=
    SecondTreeCover.badPair_recorded_two I f n normal i slack pair
  have reached : maskClock I f n normal i ≤ q.transcript.length := by
    have copyLen : min ((A I f).copies.span n) (q.transcript.length - i.val * (A I f).copies.span n) =
        (A I f).copies.span n := by
      simpa only [SharedCommitment.Copies.readCopy,List.length_take,List.length_drop] using size
    have need := (min_le_right ((A I f).copies.span n)
      (q.transcript.length - i.val * (A I f).copies.span n))
    rw [copyLen] at need
    have nonempty : 0 < (A I f).copies.span n := by
      change 0 < (A I f).firstRounds n + 3 + (A I f).secondRounds n + 1
      omega
    have endClock := maskClock_succ I f n normal i
    omega
  refine ⟨reached,(event_atMask I f n normal i slack q.transcript).mpr
    ⟨σ,first,?_,bad,?_⟩⟩
  · rw [SecondJobReplies.recorded_atCut]
    exact recorded
  · rw [wordsAt_root I.wire f n normal i slack I rfl]
    exact two

theorem thresholdFailure_atMask {C : Circuit} {R : PublicStop.Rule} {q : SampledWitness.Report C (F.width n)}
    (positive : 1 ≤ n)
    (failed : SourceMiss.thresholdFailure I f R n i normal positive
      (MaskCandidates.heavyLeaf I.wire f n normal i slack) (some q))
    (valid : SampledWitness.Valid I f C R n i positive q) :
    maskClock I f n normal i ≤ q.transcript.length ∧
      event I f n normal i slack (q.transcript.take (maskClock I f n normal i)) :=
  badPair_atMask I f n normal i slack (thresholdFailure_badPair I f R n i normal positive slack failed valid)

/-- A supported physical lookahead report with threshold failure gives
the public event before the second mask is sent. -/
theorem lookahead_atMask {C : Circuit} {R : PublicStop.Rule}
    (D : PrivateStopping.Recording C)
    (L : InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
    {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
    (plan : RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
    (t : Transcript) (mask : Message) (control : C.Control) (memory : D.Memory)
    (state : ProverInstruments.State C.memory)
    {z} {q : SampledWitness.Report C (F.width n)}
    (live : (z,some q) ∈
      (LookaheadWitness.experiment I f D R n i normal L negate positive W
        plan t mask control memory state).support)
    (failed : SourceMiss.thresholdFailure I f R n i normal positive
      (MaskCandidates.heavyLeaf I.wire f n normal i slack) (some q)) :
    maskClock I f n normal i ≤ q.transcript.length ∧
      event I f n normal i slack (q.transcript.take (maskClock I f n normal i)) :=
  badPair_atMask I f n normal i slack <|
    SecondThresholdEvent.lookahead_badPair I f R n i normal positive slack D L negate W
      plan t mask control memory state live failed

end
end OwfCommit.SecondPublicEvent
