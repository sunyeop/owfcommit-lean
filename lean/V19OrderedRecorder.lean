import V19PostMaskCut
import V19ScheduledRecorder
import V19SourceClock

/-! Place the source measurement before the remaining first-phase sends and
the root measurement after the actual mask send, before answering with a key. -/
namespace OwfCommit.V19OrderedRecorder

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument TwoPhaseCommitment
open V19BranchExecution V19PrivateStopping V19ScheduledRecorder
open scoped Classical

noncomputable section

/-- The source boundary is within its own copy, before or at the mask send.
Equality uses the source operation first and the root operation after send. -/
structure SourceClock (A : Schedule) (n : ℕ) where
  tick : Fin (A.copies.count n) → ℕ
  start_le : ∀ i, i.val * A.copies.span n ≤ tick i
  le_mask : ∀ i, tick i ≤ V19PreKeyExecution.boundary A n i

section Clock

variable (A : Schedule) (n : ℕ) (clock : SourceClock A n)

private theorem mask_room : A.firstRounds n + 1 < A.copies.span n := by
  change A.firstRounds n+1 < A.firstRounds n+3+A.secondRounds n+1
  omega

private theorem next_copy_offset (i k : Fin (A.copies.count n)) (earlier : i.val < k.val) :
    answerAt A n i < k.val*A.copies.span n := by
  have steps := Nat.mul_le_mul_right (A.copies.span n) earlier
  rw [Nat.succ_mul] at steps
  change i.val*A.copies.span n+A.firstRounds n+1 < _
  have room := mask_room A n
  omega

theorem SourceClock.injective : Function.Injective clock.tick := by
  intro i k same
  by_contra distinct
  have neq : i.val ≠ k.val := fun equal => distinct (Fin.ext equal)
  rcases lt_or_gt_of_ne neq with before | after
  · have bounded := (Nat.le_succ_of_le (clock.le_mask i)).trans_lt (next_copy_offset A n i k before)
    exact (bounded.trans_le (clock.start_le k)).ne same
  · have bounded := (Nat.le_succ_of_le (clock.le_mask k)).trans_lt (next_copy_offset A n k i after)
    exact (bounded.trans_le (clock.start_le i)).ne same.symm

def sourceAt (j : ℕ) : Option (Fin (A.copies.count n)) :=
  if h : ∃ i, clock.tick i = j then some h.choose else none

theorem sourceAt_some {j : ℕ} {i : Fin (A.copies.count n)}
    (here : sourceAt A n clock j = some i) : clock.tick i = j := by
  unfold sourceAt at here
  split at here
  · rename_i present
    rw [← Option.some.inj here]
    exact present.choose_spec
  · contradiction

theorem sourceAt_tick (i : Fin (A.copies.count n)) : sourceAt A n clock (clock.tick i) = some i := by
  have h : ∃ k, clock.tick k = clock.tick i := ⟨i,rfl⟩
  simp only [sourceAt,dite_eq_left h]
  exact congrArg some (SourceClock.injective A n clock h.choose_spec)

/-- A branch digest exchange is never a source-recording clock. -/
theorem sourceAt_digest (i : Fin (A.copies.count n)) : sourceAt A n clock (answerAt A n i) = none := by
  cases here : sourceAt A n clock (answerAt A n i) with
  | none => rfl
  | some k =>
    have time := sourceAt_some A n clock here
    by_cases earlier : k.val ≤ i.val
    · have offset := Nat.mul_le_mul_right (A.copies.span n) earlier
      have bound := clock.le_mask k
      change clock.tick k ≤ k.val*A.copies.span n+A.firstRounds n at bound
      change clock.tick k = i.val*A.copies.span n + A.firstRounds n+1 at time
      omega
    · have later := next_copy_offset A n i k (Nat.lt_of_not_ge earlier)
      exact ((later.trans_le (clock.start_le k)).ne time.symm).elim

/-- A branch digest exchange is never a root-recording clock either. -/
theorem rootAt_digest (i : Fin (A.copies.count n)) : scheduled A n (answerAt A n i+1) = none := by
  cases here : scheduled A n (answerAt A n i+1) with
  | none => rfl
  | some k =>
    have time := scheduled_some A n here
    by_cases earlier : k.val ≤ i.val
    · have offset := Nat.mul_le_mul_right (A.copies.span n) earlier
      change k.val*A.copies.span n+A.firstRounds n+1 = i.val*A.copies.span n+A.firstRounds n+1+1 at time
      omega
    · have later := next_copy_offset A n i k (Nat.lt_of_not_ge earlier)
      change k.val*A.copies.span n+A.firstRounds n+1 = answerAt A n i+1 at time
      omega

end Clock

/-- The source boundary of the actual native tree schedule. -/
def SourceClock.native {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true) :
    SourceClock (V19Grid.schedule K f) n where
  tick := V19SourceClock.boundary K f n normal
  start_le := V19SourceClock.start_le_boundary K f n normal
  le_mask := V19SourceClock.boundary_le_preKey K f n normal

/-- Source labels and stopped root lists stay in the recorder's private
classical memory. They are separate from the sender control and register. -/
structure Memory (F : NativeTargetHash.Family) (A : Schedule) (n W : ℕ) (Source : Type) where
  sources : Fin (A.copies.count n) → Source
  lists : Lists F A n W

section Recorder

variable {F : NativeTargetHash.Family} {C : Circuit} (A : Schedule) (n : ℕ) {W : ℕ} [NeZero W]
  {U Y Ω E L : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype L]
  (clock : SourceClock A n) (active : Active A n)
  (sourceInitial : Fin (A.copies.count n) → U)
  (source : Fin (A.copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (sourceSave : Fin (A.copies.count n) → Y → U)
  (root : Fin (A.copies.count n) → Transcript → Message → C.Control → U → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n)))

private abbrev Mem := Memory F A n W U

private def setSource (i : Fin (A.copies.count n)) (memory : Mem (F := F) A n (W := W) (U := U))
    (out : Y) : Mem (F := F) A n (W := W) (U := U) :=
  { memory with sources := Function.update memory.sources i (sourceSave i out) }

private def setList (i : Fin (A.copies.count n)) (memory : Mem (F := F) A n (W := W) (U := U))
    (out : StoppedOutcome Ω E L W) : Mem (F := F) A n (W := W) (U := U) :=
  { memory with lists := Function.update memory.lists i (V19RecorderInstrument.priorSlots decode out) }

private def preAction (j : ℕ) (t : Transcript) (c : C.Control) (memory : Mem (F := F) A n (W := W) (U := U)) :
    Action (Mem (F := F) A n (W := W) (U := U)) C.memory :=
  match sourceAt A n clock j with
  | none => idle memory
  | some i => if active i then captureAction (source i t c) (setSource A n sourceSave i memory) else idle memory

private def postAction (j : ℕ) (t : Transcript) (packet : Message) (c : C.Control)
    (memory : Mem (F := F) A n (W := W) (U := U)) : Action (Mem (F := F) A n (W := W) (U := U)) C.memory :=
  match scheduled A n (j+1) with
  | none => idle memory
  | some i => if active i then
      captureAction ((root i t packet c (memory.sources i)).liveStopped W) (setList A n decode i memory)
    else idle memory

/-- The source instrument runs before its native send. The root operation
runs only after the native mask has fixed the wire packet and sender state. -/
abbrev recording : Recording C where
  Memory := Mem (F := F) A n (W := W) (U := U)
  initial := ⟨sourceInitial,fun _ _ => none⟩
  capture := preAction A n clock active source sourceSave
  postSend := some (postAction A n active root decode)

/-- The actual source instrument samples its outward label and posterior at
the assigned boundary, with no capture at other clocks. -/
def sourceMeasure (j : ℕ) (t : Transcript) (c : C.Control) (memory : Mem (F := F) A n (W := W) (U := U))
    (ρ : State C.memory) : PMF (Mem (F := F) A n (W := W) (U := U) × State C.memory) :=
  match sourceAt A n clock j with
  | none => PMF.pure (memory,ρ)
  | some i => if active i then
      (V19RecorderInstrument.measured (source i t c) ρ).map fun out => (setSource A n sourceSave i memory out.1,out.2)
    else PMF.pure (memory,ρ)

omit [NeZero W] in
theorem sourceMeasure_at (i : Fin (A.copies.count n)) (enabled : active i = true)
    (t : Transcript) (c : C.Control) (memory : Memory F A n W U) (ρ : State C.memory) :
    sourceMeasure A n clock active source sourceSave (clock.tick i) t c memory ρ =
      (V19RecorderInstrument.measured (source i t c) ρ).map
        (fun out => (setSource A n sourceSave i memory out.1,out.2)) := by
  simp only [sourceMeasure,sourceAt_tick,ite_eq_left enabled]

omit [NeZero W] in
theorem pre_law (j : ℕ) (t : Transcript) (c : C.Control) (memory : Memory F A n W U) (ρ : State C.memory) :
    (preAction A n clock active source sourceSave j t c memory).run ρ =
      (sourceMeasure A n clock active source sourceSave j t c memory ρ).map (fun out => some ([],out.1,out.2)) := by
  unfold preAction sourceMeasure
  cases atSource : sourceAt A n clock j with
  | none => rw [idle_run,PMF.pure_map]
  | some i =>
    cases on : active i
    · simp [on,idle_run,PMF.pure_map]
    · simp [on,captureAction_run,PMF.map_comp,Function.comp_def]

/-- The measured root operation uses the original mask and the selected
source outcome. It publishes neither and leaves native control unchanged. -/
def rootOperation (i : Fin (A.copies.count n)) : V19PostMaskCut.Masked C (Memory F A n W U) →
    PMF (Memory F A n W U × V19SenderPreKey.Private C) :=
  V19PostMaskCut.instrumentOperation (fun t mask c (memory : Memory F A n W U) =>
      (root i t mask c (memory.sources i)).liveStopped W)
    (fun _ _ _ memory => setList A n decode i memory) (fun _ _ c _ _ => c)

theorem rootOperation_read (i : Fin (A.copies.count n)) (m : V19PostMaskCut.Masked C (Memory F A n W U))
    {o : Memory F A n W U × V19SenderPreKey.Private C}
    (seen : o ∈ (rootOperation A n root decode i m).support) :
    ∃ z : StoppedOutcome Ω E L W,
      (z,o.2.2) ∈ (V19RecorderInstrument.measured
        ((root i m.transcript m.packet m.control (m.memory.sources i)).liveStopped W) m.state).support ∧
      o.1.lists i = V19RecorderInstrument.priorSlots decode z ∧
      o.1.sources = m.memory.sources ∧ o.2.1 = m.control := by
  obtain ⟨⟨z,state⟩,read,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  exact ⟨z,read,Function.update_self _ _ _,rfl,rfl⟩

theorem post_law (i : Fin (A.copies.count n)) (enabled : active i = true)
    (m : V19PostMaskCut.Masked C (Memory F A n W U)) :
    (postAction A n active root decode (V19PreKeyExecution.boundary A n i) m.transcript m.packet m.control m.memory).run
      m.state = (rootOperation A n root decode i m).map (fun out => some ([],out.1,out.2.2)) := by
  change ((match scheduled A n (answerAt A n i) with
    | none => idle m.memory
    | some k => if active k then
        captureAction ((root k m.transcript m.packet m.control (m.memory.sources k)).liveStopped W)
          (setList A n decode k m.memory)
      else idle m.memory).run m.state) = _
  simp only [scheduled_answer,ite_eq_left enabled]
  rw [captureAction_run,rootOperation,V19PostMaskCut.instrumentOperation,PMF.map_comp]
  rfl

/-- Perform any source capture due at this clock and then call the native
sender. Both the sent packet and its posterior are sampled by that call. -/
def sourceSend (j : ℕ) (t : Transcript) (old : V19SenderPreKey.Private C) (memory : Memory F A n W U) :
    PMF (Option (V19PostMaskCut.Masked C (Memory F A n W U))) :=
  (sourceMeasure A n clock active source sourceSave j t old.1 memory old.2).bind fun before =>
    V19PostMaskCut.sendMask j t (old.1,before.2) before.1

omit [NeZero W] in
theorem sourceSend_coincident (i : Fin (A.copies.count n)) (enabled : active i = true)
    (same : clock.tick i = V19PreKeyExecution.boundary A n i)
    (t : Transcript) (old : V19SenderPreKey.Private C) (memory : Memory F A n W U) :
    sourceSend A n clock active source sourceSave (V19PreKeyExecution.boundary A n i) t old memory =
      (V19RecorderInstrument.measured (source i t old.1) old.2).bind fun out =>
        V19PostMaskCut.sendMask (V19PreKeyExecution.boundary A n i) t (old.1,out.2)
          (setSource A n sourceSave i memory out.1) := by
  rw [sourceSend,← same,sourceMeasure_at A n clock active source sourceSave i enabled,PMF.bind_map]
  rfl

private abbrev D := recording (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode

/-- The exact mask emission includes the source stage, the original sender
call, and root capture on the measured mask. This order also holds when the
source boundary and mask clock coincide. -/
theorem emit_at_mask (i : Fin (A.copies.count n)) (enabled : active i = true)
    (p : Row (D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W))) :
    emit (D A n clock active sourceInitial source sourceSave root decode) (V19PreKeyExecution.boundary A n i) p =
      (sourceSend A n clock active source sourceSave (V19PreKeyExecution.boundary A n i) p.transcript
        (p.control,p.state) p.memory).bind (fun result => match result with
          | none => PMF.pure none
          | some masked => (rootOperation A n root decode i masked).map fun out =>
              some ⟨masked.packet,masked.control,out.2.2,out.1⟩) := by
  let j := V19PreKeyExecution.boundary A n i
  let recOp := D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W)
  have first : ((recOp.capture j p.transcript p.control p.memory).run p.state) =
      (sourceMeasure A n clock active source sourceSave j p.transcript p.control p.memory p.state).map
        (fun out => some ([],out.1,out.2)) := pre_law A n clock active source sourceSave j p.transcript p.control p.memory p.state
  change (emitBefore recOp j p).bind (afterEmission recOp j p (postAction A n active root decode)) = _
  rw [emitBefore,first,PMF.bind_map,PMF.bind_bind]
  simp only [sourceSend,V19PostMaskCut.sendMask,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  congr 1
  funext before
  congr 1
  funext out
  rcases out with _ | ⟨packet,c,s⟩
  · rfl
  · let m : V19PostMaskCut.Masked C (Memory F A n W U) := ⟨p.transcript,packet,c,s,before.1⟩
    change ((postAction A n active root decode j m.transcript m.packet m.control m.memory).run m.state).map
      (fun out => out.map fun (_,saved,state) => (⟨m.packet,m.control,state,saved⟩ : Emission recOp)) = _
    rw [post_law A n active root decode i enabled m,PMF.map_comp]
    rfl

omit [NeZero W] in
theorem pre_idle (j : ℕ) (off : (sourceAt A n clock j).any active = false)
    (t : Transcript) (c : C.Control) (memory : Memory F A n W U) (state : State C.memory) :
    (preAction A n clock active source sourceSave j t c memory).run state =
      PMF.pure (some ([],memory,state)) := by
  unfold preAction
  cases here : sourceAt A n clock j with
  | none => exact idle_run memory state
  | some i =>
    have disabled : active i = false := by simpa [here,Option.any] using off
    simpa only [disabled,Bool.false_eq_true,ite_false] using idle_run memory state

theorem post_idle (j : ℕ) (off : (scheduled A n (j+1)).any active = false)
    (t : Transcript) (packet : Message) (c : C.Control) (memory : Memory F A n W U) (state : State C.memory) :
    (postAction A n active root decode j t packet c memory).run state =
      PMF.pure (some ([],memory,state)) := by
  unfold postAction
  cases here : scheduled A n (j+1) with
  | none => exact idle_run memory state
  | some i =>
    have disabled : active i = false := by simpa [here,Option.any] using off
    simpa only [disabled,Bool.false_eq_true,ite_false] using idle_run memory state

theorem capture_idle (j : ℕ) (off : (sourceAt A n clock j).any active = false)
    (p : Row (D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W))) :
    (((D A n clock active sourceInitial source sourceSave root decode).capture j p.transcript p.control p.memory).run p.state) =
      PMF.pure (some ([],p.memory,p.state)) :=
  pre_idle A n clock active source sourceSave j off p.transcript p.control p.memory p.state

theorem emit_no_post (j : ℕ) (off : (scheduled A n (j+1)).any active = false)
    (p : Row (D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W))) :
    emit (D A n clock active sourceInitial source sourceSave root decode) j p =
      emitBefore (D A n clock active sourceInitial source sourceSave root decode) j p := by
  let recOp := D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W)
  change (emitBefore recOp j p).bind (afterEmission recOp j p (postAction A n active root decode)) = _
  have idle : afterEmission recOp j p (postAction A n active root decode) = PMF.pure := by
    funext out
    cases out with
    | none => rfl
    | some e => simp only [afterEmission,post_idle A n active root decode j off,PMF.pure_map,Option.map_some]
  rw [idle,PMF.bind_pure]

/-- With both physical captures idle, the emitted packet is the ordinary
native sender output and the classical recorder memory is unchanged. -/
theorem emit_idle (j : ℕ) (beforeOff : (sourceAt A n clock j).any active = false)
    (afterOff : (scheduled A n (j+1)).any active = false)
    (p : Row (D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W))) :
    emit (D A n clock active sourceInitial source sourceSave root decode) j p =
      ((C.send j p.transcript p.control).run p.state).map fun out =>
        out.map fun (packet,c,s) => ⟨packet,c,s,p.memory⟩ := by
  rw [emit_no_post A n clock active sourceInitial source sourceSave root decode j afterOff p,emitBefore,
    capture_idle A n clock active sourceInitial source sourceSave root decode j beforeOff p,PMF.pure_bind]

/-- The digest is an ordinary native sender invocation at every copy. -/
theorem emit_at_digest (i : Fin (A.copies.count n))
    (p : Row (D A n clock active sourceInitial source sourceSave root decode (F := F) (W := W))) :
    emit (D A n clock active sourceInitial source sourceSave root decode) (answerAt A n i) p =
      ((C.send (answerAt A n i) p.transcript p.control).run p.state).map fun out =>
        out.map fun (packet,c,s) => ⟨packet,c,s,p.memory⟩ := by
  apply emit_idle A n clock active sourceInitial source sourceSave root decode
  · rw [sourceAt_digest]; rfl
  · rw [rootAt_digest]; rfl

end Recorder

end
end OwfCommit.V19OrderedRecorder
