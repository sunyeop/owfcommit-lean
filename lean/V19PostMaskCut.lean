import V19PendingPrefix
import V19FirstHitContinuation
import V19RecorderInstrument

/-! Split the selected native mask exchange before the receiver replies with
the key. The mask and the sender posterior come from one physical send. -/
namespace OwfCommit.V19PostMaskCut

open ClassicalInteraction NativeSenderOpening ProverInstruments PrefixExecution RecorderInstrument TwoPhaseCommitment
open V19KeyInjection V19PrivateStopping V19PublicKey
open scoped Classical

noncomputable section

/-- The message is already emitted. The saved sender state is the exact
conditional state of that message and sender control. -/
structure Masked (C : Circuit) (M : Type) where
  transcript : Transcript
  packet : Message
  control : C.Control
  state : State C.memory
  memory : M

/-- The operation may change the private state and attach data to it. The
wire packet and its preceding transcript remain the sender's actual ones. -/
structure Saved (C : Circuit) (M X : Type) where
  transcript : Transcript
  packet : Message
  memory : M
  data : X
  retained : V19SenderPreKey.Private C

variable {C : Circuit} {M X : Type}

/-- Call the original sender before any selected key can be used. -/
def sendMask (j : ℕ) (t : Transcript) (old : V19SenderPreKey.Private C) (memory : M) : PMF (Option (Masked C M)) :=
  ((C.send j t old.1).run old.2).map fun out =>
    out.map fun (packet,c,s) => ⟨t,packet,c,s,memory⟩

/-- Attach the result of an arbitrary post-mask operation without replacing
the measured packet. An already aborted sender stays aborted. -/
def record (operation : Masked C M → PMF (X × V19SenderPreKey.Private C)) :
    Option (Masked C M) → PMF (Option (Saved C M X))
  | none => PMF.pure none
  | some m => (operation m).map fun out => some ⟨m.transcript,m.packet,m.memory,out.1,out.2⟩

theorem record_retains (operation : Masked C M → PMF (X × V19SenderPreKey.Private C))
    (m : Masked C M) {stored : Saved C M X}
    (seen : some stored ∈ (record operation (some m)).support) :
    stored.transcript = m.transcript ∧ stored.packet = m.packet ∧ stored.memory = m.memory := by
  obtain ⟨out,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  obtain rfl := Option.some.inj same
  exact ⟨rfl,rfl,rfl⟩

/-- The selected instrument and its classical outputs depend only on the
reported transcript, immutable mask, and classical controls. Its incoming
density is passed only to the instrument's Born law and posterior. -/
def instrumentOperation {Y : Type} [Fintype Y]
    (choose : Transcript → Message → C.Control → M → Instrument Y C.memory)
    (save : Transcript → Message → C.Control → M → Y → X)
    (next : Transcript → Message → C.Control → M → Y → C.Control)
    (m : Masked C M) : PMF (X × V19SenderPreKey.Private C) :=
  (V19RecorderInstrument.measured (choose m.transcript m.packet m.control m.memory) m.state).map fun out =>
    (save m.transcript m.packet m.control m.memory out.1,
      next m.transcript m.packet m.control m.memory out.1,out.2)

theorem instrumentOperation_posterior {Y : Type} [Fintype Y]
    (choose : Transcript → Message → C.Control → M → Instrument Y C.memory)
    (save : Transcript → Message → C.Control → M → Y → X)
    (next : Transcript → Message → C.Control → M → Y → C.Control)
    (m : Masked C M) {result : X × V19SenderPreKey.Private C}
    (seen : result ∈ (instrumentOperation choose save next m).support) :
    ∃ y, result.1 = save m.transcript m.packet m.control m.memory y ∧
      result.2.1 = next m.transcript m.packet m.control m.memory y ∧
      let B := SourceRootReadout.branchOperator (choose m.transcript m.packet m.control m.memory) y m.state.density
      result.2.2.density = B.trace.re⁻¹ • B := by
  obtain ⟨⟨y,s⟩,supported,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  exact ⟨y,rfl,rfl,V19RecorderInstrument.measured_posterior _ _ supported⟩

/-- Execute the actual stopped root recorder after seeing the real mask.
The list contains only earlier accepted root trials. -/
def liveStoppedOperation {F : NativeTargetHash.Family} {n W : ℕ} [NeZero W]
    {Ω E B : Type} [Fintype Ω] [Fintype E] [Fintype B]
    (plan : Transcript → Message → C.Control → M → Plan Ω E B C.memory)
    (decode : B → Option (Bits (F.width n))) :
    Masked C M → PMF (V19RecordedRun.Slots F n W × V19SenderPreKey.Private C) :=
  instrumentOperation (fun t p c memory => (plan t p c memory).liveStopped W)
    (fun _ _ _ _ => V19RecorderInstrument.priorSlots decode) (fun _ _ c _ _ => c)

/-- The post-mask stage can be omitted without altering the private state. -/
def identity (m : Masked C M) : PMF (Unit × V19SenderPreKey.Private C) :=
  PMF.pure ((),m.control,m.state)

variable (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
private abbrev P := R.protocol A.copies.protocol
private abbrev Native := Position C (P A R) n

/-- Complete the real public exchange, taking the reply on the already
emitted mask and resuming with the post-mask private state. -/
def complete (tape : Tape A n) : Option (Saved C M X) → Option (Native (C := C) A n R)
  | none => none
  | some saved =>
    let t := saved.transcript ++ [(saved.packet,(P A R).reply n tape saved.transcript saved.packet)]
    if R.valid n t then some ⟨tape,t,saved.retained.1,saved.retained.2⟩ else none

/-- After the key exchange, resume the original native sender. The private
record can be retained by later scoring without passing it to that sender. -/
def suffix (tape : Tape A n) (j later : ℕ) (saved : Option (Saved C M X)) :
    PMF (Option (X × Option (Native (C := C) A n R))) :=
  match saved with
  | none => PMF.pure none
  | some row =>
    (V19FirstHitContinuation.suffix A n R (j+1) (complete A n R tape saved) later).map fun p => some (row.data,p)

theorem complete_live (tape : Tape A n) (saved : Saved C M X) (p : Native (C := C) A n R)
    (live : complete A n R tape (some saved) = some p) :
    p.transcript = saved.transcript ++
      [(saved.packet,(P A R).reply n tape saved.transcript saved.packet)] ∧
    p.control = saved.retained.1 ∧ p.state = saved.retained.2 := by
  dsimp only [complete] at live
  split at live
  · cases live
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

/-- Splitting the exchange and inserting the identity gives the actual native
transition from the same private state. -/
theorem identity_exchange (j : ℕ) (p : Native (C := C) A n R) (memory : M) :
    (((sendMask j p.transcript (p.control,p.state) memory).bind (record identity)).map
      (complete A n R p.tape)) = (process C (P A R) n (R.valid n)).advance j (some p) := by
  have store : record (identity (C := C) (M := M)) =
      PMF.pure ∘ Option.map (fun m => (⟨m.transcript,m.packet,m.memory,(),m.control,m.state⟩ : Saved C M Unit)) := by
    funext o
    cases o with
    | none => rfl
    | some m => simp [record,identity,PMF.pure_map,Function.comp_apply]
  rw [store,PMF.bind_pure_comp]
  simp only [sendMask,PMF.map_comp,Process.advance,process]
  congr 1
  funext out
  rcases out with _ | ⟨m,c,s⟩ <;> rfl

/-- With the identity, forgetting the post-mask data gives the ordinary
native transition and every subsequent step of the same sender. -/
theorem identity_suffix (j later : ℕ) (p : Native (C := C) A n R) (memory : M) :
    (((sendMask j p.transcript (p.control,p.state) memory).bind (record identity)).bind
      (suffix A n R p.tape j later)).map (fun o => o.bind Prod.snd) =
      ((process C (P A R) n (R.valid n)).advance j (some p)).bind (fun q =>
        V19FirstHitContinuation.suffix A n R (j+1) q later) := by
  have dead (k : ℕ) : V19FirstHitContinuation.suffix (C := C) A n R (j+1) none k = PMF.pure none := by
    induction k with
    | zero => rfl
    | succ k ih => rw [V19FirstHitContinuation.suffix,ih,PMF.pure_bind]; rfl
  rw [PMF.map_bind,← identity_exchange A n R j p memory,PMF.bind_map]
  congr 1
  funext saved
  cases saved with
  | none => simp [suffix,complete,Function.comp_apply,dead,PMF.pure_map]
  | some saved =>
    simp only [suffix,Function.comp_apply,PMF.map_comp]
    exact PMF.map_id _

section Pending

variable (D : Recording C) (choose : Predicate D A n) (active : Active A n)

private def sendPending (j : ℕ) : Option (Row D) → PMF (Option (Masked C D.Memory))
  | none => PMF.pure none
  | some p => sendMask j p.transcript (p.control,p.state) p.memory

/-- The actual pending prefix emits its mask. The key has not been sent and
the old private lists are retained at their original weight. -/
def maskLaw (i : Fin (A.copies.count n)) (tape : Tape A n) : PMF (Option (Masked C D.Memory)) :=
  let cut := V19PreKeyExecution.boundary A n i
  ((pruned D A n R choose tape active).run cut).bind (sendPending D cut)

theorem maskLaw_key (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (key other : Bits (A.setup n).keyWidth) (z : Rest A n i) :
    maskLaw A n R D choose active i (inject A n i key z) =
      maskLaw A n R D choose active i (inject A n i other z) := by
  exact congrArg (fun μ : PMF (Option (Row D)) => μ.bind (sendPending D (V19PreKeyExecution.boundary A n i)))
    (V19PendingPrefix.run_before_key D A n R choose active normal i key other z _ le_rfl)

theorem maskLaw_clock (i : Fin (A.copies.count n)) (tape : Tape A n) {m : Masked C D.Memory}
    (seen : some m ∈ (maskLaw A n R D choose active i tape).support) :
    m.transcript.length = V19PreKeyExecution.boundary A n i := by
  unfold maskLaw at seen
  obtain ⟨o,h,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases o with _ | p
  · simp [sendPending] at hm
  · have prefixClock := (V19PendingPrefix.supported D A n R choose active tape _ h).1
    change some m ∈ (sendMask (V19PreKeyExecution.boundary A n i) p.transcript (p.control,p.state) p.memory).support at hm
    obtain ⟨out,_,emitted⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    rcases out with _ | ⟨packet,c,s⟩
    · cases emitted
    · have tEq : p.transcript = m.transcript := congrArg Masked.transcript (Option.some.inj emitted)
      simpa only [tEq] using prefixClock

/-- With a fixed placeholder key the pending mask and post-mask operation
run before the external native challenge is sampled. -/
def before (i : Fin (A.copies.count n)) (rests : Rest A n i)
    (operation : Masked C D.Memory → PMF (X × V19SenderPreKey.Private C)) : PMF (Option (Saved C D.Memory X)) :=
  ((V19PendingPrefix.pendingBefore D A n R choose i rests active).bind
    (sendPending D (V19PreKeyExecution.boundary A n i))).bind (record operation)

end Pending

section NativeKey

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := V19Grid.schedule I.wire f

/-- A legal emitted mask receives the supplied key's exact serialization. -/
theorem reply_injected (normal : (S I f).normal n = true) (i : Fin ((S I f).copies.count n))
    (m : Masked C M) (clock : m.transcript.length = V19PreKeyExecution.boundary (S I f) n i)
    (legal : R.valid n m.transcript && R.senderOK n m.transcript m.packet &&
      (InteractiveHashing.decodeBits ((S I f).inputPred n+1) m.packet).isSome)
    (key : Index.Keys F n) (rests : Rest (S I f) n i) :
    (P (S I f) R).reply n (inject (S I f) n i (send I f n key) rests) m.transcript m.packet =
      List.ofFn (send I f n key) := by
  let off := i.val*(S I f).copies.span n
  let pre := m.transcript.take off
  let localWire := m.transcript.drop off
  have clock' : m.transcript.length = off + (S I f).firstRounds n := clock
  have lengthPre : pre.length = off := by simp [pre,Nat.min_eq_left (show off ≤ m.transcript.length by omega)]
  have lengthLocal : localWire.length = (S I f).firstRounds n := by simp [localWire]; omega
  have joined : pre ++ localWire = m.transcript := List.take_append_drop _ _
  simpa only [joined,legal,ite_true] using
    (V19KeyInjection.at_key (S I f) n i R normal (send I f n key) rests pre localWire lengthPre lengthLocal m.packet)

variable (D : Recording C) (choose : Predicate D (S I f) n) (active : Active (S I f) n)
  (i : Fin ((S I f).copies.count n))
  (operation : Masked C D.Memory → PMF (X × V19SenderPreKey.Private C))

/-- Sample the actual mask and its posterior, perform any operation on them,
then draw and reinsert the native challenge. The full tape and retained
operation output are available to the continuation. -/
theorem replay_native {Y : Type} (normal : (S I f).normal n = true)
    (after : Option (Saved C D.Memory X) → Tape (S I f) n → PMF Y) :
    ((PMF.uniformOfFintype (Tape (S I f) n)).bind fun tape =>
      ((maskLaw (S I f) n R D choose active i tape).bind (record operation)).bind fun saved => after saved tape) =
      (PMF.uniformOfFintype (Rest (S I f) n i)).bind fun z =>
        (before (S I f) n R D choose active i z operation).bind fun saved =>
          (Index.keys F n).bind fun key => after saved (inject (S I f) n i (send I f n key) z) := by
  simpa only [maskLaw,before,PMF.bind_bind] using
    (V19PendingPrefix.replay_native D n R I f normal i choose active
      (fun _ p => (sendPending D (V19PreKeyExecution.boundary (S I f) n i) p).bind (record operation)) after)

/-- The same law holds when the continued experiment answers the actual
packet and runs the remaining native sender steps. -/
theorem replay_suffix (normal : (S I f).normal n = true) (later : ℕ) :
    ((PMF.uniformOfFintype (Tape (S I f) n)).bind fun tape =>
      ((maskLaw (S I f) n R D choose active i tape).bind (record operation)).bind
        (suffix (S I f) n R tape (V19PreKeyExecution.boundary (S I f) n i) later)) =
      (PMF.uniformOfFintype (Rest (S I f) n i)).bind fun z =>
        (before (S I f) n R D choose active i z operation).bind fun saved =>
          (Index.keys F n).bind fun key =>
            suffix (S I f) n R (inject (S I f) n i (send I f n key) z)
              (V19PreKeyExecution.boundary (S I f) n i) later saved :=
  replay_native n R I f D choose active i operation normal
    (fun saved tape => suffix (S I f) n R tape (V19PreKeyExecution.boundary (S I f) n i) later saved)

end NativeKey

end
end OwfCommit.V19PostMaskCut
