import OwfCommit.Recording.Coverage.RecordingTransfer
import OwfCommit.Recording.Coverage.PendingArrival
import OwfCommit.Recording.Coverage.PendingPrefix
import OwfCommit.Trees.ExchangeGrammar

/-!
In the comparison with a recorded execution, only quantum capture at an active step
before the key arrives contributes a loss.
-/
namespace OwfCommit.CaptureStep
open PrivateStopping RecordedFirstHit RecordingTransfer KeyInjection
open NativeSenderOpening RecorderInstrument PublicHashKey
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ)
private abbrev A := ProtocolGrid.schedule K f
private abbrev R := ExchangeGrammar.rule K f
variable (D : Recording C) (choose : Predicate D (A K f) n) (active : Active (A K f) n)
  (tape : Tape (A K f) n) (normal : (A K f).normal n = true)
  (terminal : Option (FirstHitContinuation.Native (C := C) (A K f) n (R K f)) → PMF Bool) (horizon : ℕ)

include normal in
theorem already_rejected {j : ℕ} (p : Row D) (clock : p.transcript.length = j) (out : Option (Emission D))
    (bad : malformedReply D (A K f) n (R K f) active tape j p out = true) :
    unfilteredPosition D (A K f) n (R K f) tape p out = none := by
  cases out with
  | none => rfl
  | some e =>
    cases here : scheduled (A K f) n j with
    | none => simp [malformedReply,here] at bad
    | some i =>
      let r := wire (A K f) n (R K f) tape p.transcript e.digest
      have width := ExchangeGrammar.branch_reply_width K f n normal i p.transcript
        (clock.trans (scheduled_some (A K f) n here).symm) e.digest r
      have invalid : (R K f).valid n (p.transcript ++ [(e.digest,r)]) = false := by
        rw [PublicStop.Rule.valid_snoc,width]
        have neq : r.length ≠ 1 := by simpa [malformedReply,here,r] using (Bool.and_eq_true_iff.mp bad).2
        simp [neq]
      change ((if (R K f).valid n (p.transcript ++ [(e.digest,r)]) then some _ else none).map _) = none
      simp [invalid]

include normal in
theorem pending_recorded (j : ℕ) (p : Row D) (clock : p.transcript.length = j) :
    pendingRecorded D (A K f) n (R K f) choose active tape terminal horizon j (some p) =
      pendingCapture D (A K f) n (R K f) tape terminal horizon j (some p) := by
  apply pendingRecorded_eq_capture
  exact fun out _ => already_rejected K f n D active tape normal p clock out

private theorem idle_score (without : D.postSend = none) (j : ℕ)
    (idle : ∀ p : Row D, (D.capture j p.transcript p.control p.memory).run p.state = PMF.pure (some ([],p.memory,p.state))) :
    pendingCapture D (A K f) n (R K f) tape terminal horizon j =
      pendingOrdinary D (A K f) n (R K f) tape terminal horizon j := by
  funext p
  cases p with
  | none => rfl
  | some p => exact pendingCapture_eq_ordinary D (A K f) n (R K f) tape terminal horizon j p (idle p) (emit_of_no_post D without j p)

variable {W : ℕ} [NeZero W] {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((A K f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n)))
private abbrev rec := PreKeyRecorder.selectedRecording (W := W) (A K f) n plan decode active
variable (hit : Predicate (rec K f n active plan decode (W := W)) (A K f) n)
private abbrev prior (j : ℕ) := (pruned (rec K f n active plan decode (W := W)) (A K f) n (R K f) hit tape active).run j

/-- At a live recording row both continuations start from the actual
conditional state. Capture first samples the stopped instrument's joint
outcome, saving its list and resuming the ordinary test on its posterior. -/
theorem capture_score (i : Fin ((A K f).copies.count n)) (eligible : active i = true)
    (p : Option (PendingArrival.Saved (A K f) n plan decode active (W := W))) :
    let j := PreKeyExecution.boundary (A K f) n i
    pendingCapture (rec K f n active plan decode) (A K f) n (R K f) tape terminal horizon j p =
      (PendingArrival.capture (W := W) (A K f) n plan decode active i p).bind
        (pendingOrdinary (rec K f n active plan decode) (A K f) n (R K f) tape terminal horizon j) := by
  dsimp only
  cases p with
  | none => simp [pendingCapture,PendingArrival.capture,pendingOrdinary,PMF.pure_bind]
  | some p =>
    simp only [pendingCapture,emit_of_no_post (rec K f n active plan decode (W := W)) rfl,emitBefore,PMF.bind_bind,PendingArrival.capture]
    rw [PreKeyRecorder.selected_capture (A K f) n plan decode active i,ite_eq_left eligible]
    simp only [PMF.bind_map,Function.comp_def]
    congr 1
    funext saved
    let cut := PreKeyExecution.boundary (A K f) n i
    let protocol := (R K f).protocol (A K f).copies.protocol
    let pos : Position C protocol n := ⟨tape,p.transcript,p.control,saved.2.2⟩
    change _ = ((((C.send cut p.transcript p.control).run saved.2.2).map
      (NativeSenderOpening.reply C protocol n ((R K f).valid n) pos)).bind fun q =>
        (FirstHitContinuation.suffix (A K f) n (R K f) (cut+1) q (horizon-(cut+1))).bind terminal)
    rw [PMF.bind_map]
    apply congrArg (fun g => ((C.send cut p.transcript p.control).run saved.2.2).bind g)
    funext out
    rcases out with _ | ⟨m,c,s⟩
    · rfl
    · simp only [Function.comp_apply,unfilteredPosition,Option.map_some,Option.bind_some,
        NativeSenderOpening.reply,NativeSenderOpening.exchange,answer,pos,protocol,wire]
      let t := p.transcript ++ [(m,protocol.reply n tape p.transcript m)]
      let b := (R K f).valid n t
      let finish := fun (q : Option (Position C protocol n)) =>
        (FirstHitContinuation.suffix (A K f) n (R K f) (cut+1) q (horizon-(cut+1))).bind terminal
      change finish ((if b then some (⟨t,c,s,Function.update p.memory i saved.1⟩ : Row (rec K f n active plan decode))
        else none).map (fun q => ⟨tape,q.transcript,q.control,q.state⟩)) =
        finish (if b then some ⟨tape,t,c,s⟩ else none)
      cases b <;> rfl

include normal in
theorem captured_loss (j : ℕ) :
    let D := rec K f n active plan decode (W := W)
    let μ := prior K f n active tape plan decode hit (W := W) j
    pendingLoss D (A K f) n (R K f) hit active tape terminal horizon j =
      ((μ.bind (pendingOrdinary D (A K f) n (R K f) tape terminal horizon j)) true).toReal -
      ((μ.bind (pendingCapture D (A K f) n (R K f) tape terminal horizon j)) true).toReal := by
  let D := rec K f n active plan decode (W := W)
  let μ := prior K f n active tape plan decode hit (W := W) j
  have eq : μ.bind (pendingRecorded D (A K f) n (R K f) hit active tape terminal horizon j) =
      μ.bind (pendingCapture D (A K f) n (R K f) tape terminal horizon j) := by
    rw [← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
    congr 1
    funext p hp
    cases p with
    | none => rfl
    | some p =>
      exact pending_recorded K f n D hit active tape normal terminal horizon j p
        (PendingPrefix.supported D (A K f) n (R K f) hit active tape j hp).1
  exact congrArg (fun q : PMF Bool =>
    ((μ.bind (pendingOrdinary D (A K f) n (R K f) tape terminal horizon j)) true).toReal - (q true).toReal) eq

private theorem rec_no_post : (rec K f n active plan decode (W := W)).postSend = none := rfl

-- The identity applies to the whole instrument. Keep its Kraus matrices folded here.
set_option allowUnsafeReducibility true in
attribute [local irreducible] ProverInstruments.Action.run PMF.pure PreKeyRecorder.selectedRecording

include normal in
theorem loss_off (j : ℕ) (off : (scheduled (A K f) n (j+1)).any active = false) :
    pendingLoss (rec K f n active plan decode (W := W)) (A K f) n (R K f) hit active tape terminal horizon j = 0 := by
  refine (captured_loss K f n active tape normal terminal horizon plan decode hit (W := W) j).trans ?_
  let Q := PreKeyRecorder.selectedRecording (F := F) (C := C) (W := W) (A K f) n plan decode active
  have idle (p : Row Q) : (Q.capture j p.transcript p.control p.memory).run p.state = PMF.pure (some ([],p.memory,p.state)) :=
    PreKeyRecorder.selected_idle (C := C) (F := F) (W := W) (A K f) n plan decode active j off p
  have eq := idle_score K f n Q tape terminal horizon (rec_no_post K f n active plan decode (W := W)) j idle
  exact sub_eq_zero.mpr (congrArg (fun g => (((prior K f n active tape plan decode hit (W := W) j).bind g) true).toReal) eq.symm)

end
end OwfCommit.CaptureStep
