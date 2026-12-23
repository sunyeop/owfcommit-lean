import V19SourceInstrument
import NativeSourcePair
import V19OrderedArrival

/-! An internal abort reported by the source estimate or repair stops the
native sender. A recorded trial failure still goes through repair. -/
namespace OwfCommit.V19SourceAbort

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open V19PrivateStopping V19RecorderInstrument V19SourceInstrument
open scoped Classical ENNReal

noncomputable section

section GuardedAction

variable {Y Memory : Type} [Fintype Y] {d : ℕ}

/-- Keep the source instrument and suppress the report on a failed label. -/
def guardedAction (I : Instrument Y d) (guard : Y → Bool) (save : Y → Memory) :
    Action Memory d :=
  let capture := V19ScheduledRecorder.captureAction I save
  { capture with
    report := fun j => if guard ((Fintype.equivFin Y).symm j) then capture.report j else none }

/-- The successful reports and aborts have the weights of the original
instrument, with the corresponding posterior on each successful report. -/
theorem guardedAction_run (I : Instrument Y d) (guard : Y → Bool) (save : Y → Memory) (ρ : State d) :
    (guardedAction I guard save).run ρ =
      (measured I ρ).map (fun out => if guard out.1 then some ([],save out.1,out.2) else none) := by
  let e := Fintype.equivFin Y
  let capture := V19ScheduledRecorder.captureAction I save
  change (capture.outcomeLaw ρ).map
    (fun j => (if guard (e.symm j) then capture.report j else none).map
      (fun (m,c) => (m,c,capture.posterior ρ j))) =
    (((capture.outcomeLaw ρ).map e.symm).map (fun y => (y,capture.posterior ρ (e y)))).map
      (fun out => if guard out.1 then some ([],save out.1,out.2) else none)
  simp only [PMF.map_comp, Function.comp_def, Equiv.apply_symm_apply]
  congr 1
  funext j
  cases guard (e.symm j) <;> rfl

end GuardedAction

section FailedRecord

open SourceStopExecution SourceStopExecution.Recorder

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
variable (R : Operations sites padded d estimates seeds indices fingerprints Image)
variable [Nonempty (Fin seeds)]

/-- A raw failure of the opening read still has the original estimate and
seed. The exact branch mass includes the repair measurement. -/
theorem draw_failed_record (s : Memory d) (c : Fin padded) (e : Fin estimates)
    (g : Fin seeds) (ok : Bool) :
    R.draw s c (some (e,g,none,ok)) =
      NativeSourcePair.firstCoarse R s c (some (e,g,none)) *
        Quantum.law (R.repair e c g none) (R.repairedInput s.state e c g none) ok := by
  rw [NativeSourcePair.draw_eq_firstCoarse, PMF.bind_apply, tsum_eq_single (some (e,g,none))]
  · congr 1
    rw [NativeSourcePair.repairFirst, PMF.map_apply, tsum_eq_single ok]
    · simp
    · intro b hb
      have ne : (some (e,g,none,ok) : Outcome estimates seeds indices fingerprints) ≠
          some (e,g,none,b) := by simpa using hb.symm
      simp [ne]
  · intro o ho
    have zero : NativeSourcePair.repairFirst R s c o (some (e,g,none,ok)) = 0 := by
      rcases o with _ | ⟨e',g',z'⟩
      · simp [NativeSourcePair.repairFirst, PMF.pure_apply]
      · have ne (b : Bool) : (some (e,g,none,ok) : Outcome estimates seeds indices fingerprints) ≠
            some (e',g',z',b) := by
          intro eq
          apply ho
          exact (congrArg (Option.map (fun p : Fin estimates × Fin seeds × Record indices fingerprints × Bool =>
            (p.1,p.2.1,p.2.2.1))) eq).symm
        simp [NativeSourcePair.repairFirst, PMF.map_apply, ne]
    simp [zero]

omit [Nonempty (Fin seeds)] in
/-- Rejection retains its seed but supplies no positive candidate.
Continuation uses the true posterior of the reported repair branch. -/
theorem advance_failed_record (s : Memory d) (c : Fin padded) (e : Fin estimates)
    (g : Fin seeds) (ok : Bool) :
    R.advance s c (some (e,g,none,ok)) =
      ⟨ok, Quantum.posterior (R.repair e c g none) (R.repairedInput s.state e c g none) ok⟩ ∧
    Operations.observed (some (e,g,none,ok) : Outcome estimates seeds indices fingerprints) =
      some (g,none) ∧
    R.positive c (some (e,g,none,ok)) = none := by
  exact ⟨rfl,rfl,rfl⟩

omit [Nonempty (Fin seeds)] in
/-- A missing estimate stops the loop before a trial record or repair. -/
theorem advance_no_estimate (s : Memory d) (c : Fin padded) :
    R.advance s c none = ⟨false,s.state⟩ := rfl

end FailedRecord

section Ordered

variable {F : NativeTargetHash.Family} {C : Circuit} {W T sites padded estimates seeds indices fingerprints : ℕ}
  {Image : Type} [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (clock : V19OrderedRecorder.SourceClock A n)
  (active : Active A n)
  (ops : Fin (A.copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)

local notation "Source" => Saved T padded estimates seeds indices fingerprints sites
local notation "Mem" => V19OrderedRecorder.Memory F A n W Source
local notation "Handoff" =>
  V19SourceCapture.Capture T padded C.memory estimates seeds indices fingerprints × (Fin sites → Option ℕ)

private def saveAt (i : Fin (A.copies.count n)) (memory : Mem) (source : Source) : Mem :=
  { memory with sources := Function.update memory.sources i source }

/-- Only a successful stopping estimate reports a continuation to the
native sender. A blank trial record does not enter this test. -/
def capture (j : ℕ) (t : Transcript) (c : C.Control) (memory : Mem) : Action Mem C.memory :=
  match V19OrderedRecorder.sourceAt A n clock j with
  | none => V19ScheduledRecorder.idle memory
  | some i => if active i then
      guardedAction (orderedSource (T := T) A n ops i t c)
        (fun y => (save y).estimate.isSome) (fun y => saveAt A n i memory (save y))
    else V19ScheduledRecorder.idle memory

/-- Project the actual handoff to the optional report understood by the
native recording action. -/
def handoffReport (i : Fin (A.copies.count n)) (memory : Mem) (p : Handoff) :
    Option (Message × (Mem × State C.memory)) :=
  let q := splitHandoff p
  q.2.map fun σ => ([],saveAt A n i memory q.1,σ)

omit [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] in
theorem handoffReport_eq_none (i : Fin (A.copies.count n)) (memory : Mem) (p : Handoff) :
    handoffReport A n i memory p = none ↔ p.1.terminal = none := by
  cases h : p.1.terminal <;> simp [handoffReport, splitHandoff, h]

/-- At the source cut the action reports exactly the capture's successful
posterior and memory. Every failed capture maps to the abort report. -/
theorem capture_at (i : Fin (A.copies.count n)) (enabled : active i = true)
    (t : Transcript) (c : C.Control) (memory : Mem) (ρ : State C.memory) :
    (capture A n clock active ops (clock.tick i) t c memory).run ρ =
      (V19SourceCapture.handoff (ops i t c) ⟨true,ρ⟩).map (handoffReport A n i memory) := by
  simp only [capture, V19OrderedRecorder.sourceAt_tick, enabled, ite_true, guardedAction_run, orderedSource]
  let report (q : Source × Option (State C.memory)) : Option (Message × (Mem × State C.memory)) :=
    q.2.map fun σ => ([],saveAt A n i memory q.1,σ)
  change _ = (V19SourceCapture.handoff (ops i t c) ⟨true,ρ⟩).map (report ∘ splitHandoff)
  rw [← PMF.map_comp splitHandoff _ report, ← orderedInstrument_eq_handoff (T := T) (ops i t c) ρ,
    PMF.map_comp]
  congr 1
  funext out
  cases h : (save out.1).estimate <;> simp [h, report]

section Recording

variable [NeZero W] {Ω E L : Type} [Fintype Ω] [Fintype E] [Fintype L]
  (sourceInitial : Fin (A.copies.count n) → Saved T padded estimates seeds indices fingerprints sites)
  (root : Fin (A.copies.count n) → Transcript → Message → C.Control →
    Saved T padded estimates seeds indices fingerprints sites → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n)))

/-- Use guarded source capture and the original post-send root operation. -/
abbrev recording : Recording C :=
  { V19OrderedRecorder.recording (F := F) (W := W) A n clock active sourceInitial
      (orderedSource (T := T) A n ops) (fun _ => save) root decode with
    capture := capture (F := F) (W := W) A n clock active ops }

local notation "D" => recording (F := F) (W := W) A n clock active ops sourceInitial root decode

/-- The original sender is sampled only in the successful report branch,
on the exact source posterior and with the saved source entry. -/
def sendReport (j : ℕ) (p : Row D) :
    Option (Message × (Mem × State C.memory)) → PMF (Option (Emission D))
  | none => PMF.pure none
  | some (_,memory,σ) => ((C.send j p.transcript p.control).run σ).map fun out =>
      out.map fun (packet,control,τ) => ⟨packet,control,τ,memory⟩

theorem sendReport_abort (i : Fin (A.copies.count n)) (p : Row D) (out : Handoff)
    (failed : out.1.terminal = none) :
    sendReport A n clock active ops sourceInitial root decode (clock.tick i) p
      (handoffReport A n i p.memory out) = PMF.pure none := by
  rw [(handoffReport_eq_none A n i p.memory out).mpr failed]
  rfl

theorem emitBefore_at_source (i : Fin (A.copies.count n)) (enabled : active i = true) (p : Row D) :
    emitBefore D (clock.tick i) p =
      (V19SourceCapture.handoff (ops i p.transcript p.control) ⟨true,p.state⟩).bind fun out =>
        sendReport A n clock active ops sourceInitial root decode (clock.tick i) p
          (handoffReport A n i p.memory out) := by
  unfold emitBefore
  change ((capture A n clock active ops (clock.tick i) p.transcript p.control p.memory).run p.state).bind
    _ = _
  rw [capture_at A n clock active ops i enabled, PMF.bind_map]
  congr 1
  funext out
  simp only [Function.comp_apply]
  cases handoffReport A n i p.memory out with
  | none => rfl
  | some report =>
    obtain ⟨_,_,_⟩ := report
    rfl

/-- The actual ordered emitter is sequential. When the source and mask
clocks coincide, the root receives only the already emitted mask branch. -/
theorem emit_at_source (i : Fin (A.copies.count n)) (enabled : active i = true) (p : Row D) :
    emit D (clock.tick i) p =
      (V19SourceCapture.handoff (ops i p.transcript p.control) ⟨true,p.state⟩).bind fun out =>
        let sent := sendReport A n clock active ops sourceInitial root decode (clock.tick i) p
          (handoffReport A n i p.memory out)
        match (D).postSend with
        | none => sent
        | some op => sent.bind (afterEmission D (clock.tick i) p op) := by
  unfold emit
  cases (D).postSend <;> simp only [emitBefore_at_source A n clock active ops sourceInitial root decode i enabled,
    PMF.bind_bind]

/-- Outside an active source clock the guarded capture is the identity. -/
theorem capture_idle (j : ℕ) (off : (V19OrderedRecorder.sourceAt A n clock j).any active = false)
    (p : Row D) : ((D).capture j p.transcript p.control p.memory).run p.state =
      PMF.pure (some ([],p.memory,p.state)) := by
  change (capture A n clock active ops j p.transcript p.control p.memory).run p.state = _
  unfold capture
  cases here : V19OrderedRecorder.sourceAt A n clock j with
  | none => exact V19ScheduledRecorder.idle_run p.memory p.state
  | some i =>
    have disabled : active i = false := by simpa [here] using off
    simpa only [disabled, Bool.false_eq_true, ite_false] using
      V19ScheduledRecorder.idle_run p.memory p.state

/-- Outside an active root mask clock the full emitter is the guarded
source stage followed by the ordinary sender. -/
theorem emit_no_post (j : ℕ) (off : (scheduled A n (j+1)).any active = false) (p : Row D) :
    emit D j p = emitBefore D j p := by
  unfold emit
  change (emitBefore D j p).bind _ = _
  calc
    _ = (emitBefore D j p).bind PMF.pure := by
      congr 1
      funext out
      cases out with
      | none => rfl
      | some e =>
        simp only [afterEmission, V19OrderedRecorder.post_idle (F := F) (W := W)
          A n active root decode j off, PMF.pure_map, Option.map_some]
    _ = _ := PMF.bind_pure _

/-- The digest clock invokes the original sender and preserves its private
source and root memory. -/
theorem emit_at_digest (i : Fin (A.copies.count n)) (p : Row D) :
    emit D (V19BranchExecution.answerAt A n i) p =
      ((C.send (V19BranchExecution.answerAt A n i) p.transcript p.control).run p.state).map fun out =>
        out.map fun (packet,c,s) => ⟨packet,c,s,p.memory⟩ := by
  have sourceOff : (V19OrderedRecorder.sourceAt A n clock (V19BranchExecution.answerAt A n i)).any active = false := by
    rw [V19OrderedRecorder.sourceAt_digest]
    rfl
  have rootOff : (scheduled A n (V19BranchExecution.answerAt A n i+1)).any active = false := by
    rw [V19OrderedRecorder.rootAt_digest]
    rfl
  rw [emit_no_post A n clock active ops sourceInitial root decode _ rootOff p, emitBefore,
    capture_idle A n clock active ops sourceInitial root decode _ sourceOff p, PMF.pure_bind]

/-- The physically recorded root slots survive the digest exchange. -/
theorem digestSlots (i : Fin (A.copies.count n)) :
    V19OrderedArrival.DigestSlots D A n i V19OrderedRecorder.Memory.lists := by
  intro p e seen
  rw [emit_at_digest A n clock active ops sourceInitial root decode i p] at seen
  obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  rcases out with _ | ⟨packet,c,s⟩
  · cases read
  · exact congrArg (fun v : Emission D => v.memory.lists i) (Option.some.inj read).symm

/-- At a mask clock separated from active source capture, run the original
root instrument on the mask actually emitted by the native sender. -/
theorem emit_at_mask (i : Fin (A.copies.count n)) (enabled : active i = true)
    (off : (V19OrderedRecorder.sourceAt A n clock (V19PreKeyExecution.boundary A n i)).any active = false)
    (p : Row D) :
    emit D (V19PreKeyExecution.boundary A n i) p =
      (V19PostMaskCut.sendMask (V19PreKeyExecution.boundary A n i) p.transcript
        (p.control,p.state) p.memory).bind (fun result => match result with
          | none => PMF.pure none
          | some masked =>
            (V19OrderedRecorder.rootOperation (F := F) (W := W) A n root decode i masked).map fun out =>
              some ⟨masked.packet,masked.control,out.2.2,out.1⟩) := by
  unfold emit
  change (emitBefore D (V19PreKeyExecution.boundary A n i) p).bind _ = _
  rw [emitBefore, capture_idle A n clock active ops sourceInitial root decode _ off p, PMF.pure_bind,
    V19PostMaskCut.sendMask, PMF.bind_map, PMF.bind_map]
  congr 1
  funext out
  rcases out with _ | ⟨packet,c,s⟩
  · rfl
  · let m : V19PostMaskCut.Masked C Mem := ⟨p.transcript,packet,c,s,p.memory⟩
    simp only [Function.comp_apply, Option.map_some, afterEmission]
    rw [V19OrderedRecorder.post_law (F := F) (W := W) A n active root decode i enabled m, PMF.map_comp]
    rfl

end Recording
end Ordered

/-- The actual v19 clocks put every source capture outside the mask tick,
so the mask law applies to its native scheduler. -/
theorem native_source_off_at_mask {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (normal : (V19Grid.schedule K f).normal n = true) (active : Active (V19Grid.schedule K f) n)
    (i : Fin ((V19Grid.schedule K f).copies.count n)) :
    (V19OrderedRecorder.sourceAt (V19Grid.schedule K f) n
      (V19OrderedRecorder.SourceClock.native K f n normal)
      (V19PreKeyExecution.boundary (V19Grid.schedule K f) n i)).any active = false := by
  cases here : V19OrderedRecorder.sourceAt (V19Grid.schedule K f) n
      (V19OrderedRecorder.SourceClock.native K f n normal)
      (V19PreKeyExecution.boundary (V19Grid.schedule K f) n i) with
  | none => rfl
  | some k =>
    exact (V19SourceClock.source_key_disjoint K f n normal k i
      (V19OrderedRecorder.sourceAt_some _ _ _ here)).elim

end
end OwfCommit.V19SourceAbort


