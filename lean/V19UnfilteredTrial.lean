import V19NativeTrial

/-! At a fixed receiver tape, the reflected continuation supplies its word
before the captured list is consulted. -/
namespace OwfCommit.V19UnfilteredTrial

open ClassicalInteraction NativeSenderOpening ProverInstruments Matrix CompilerTarget
open V19PrivateStopping V19OrderedArrival V19BranchExecution V19PublicKey V19RecordedRun V19KeyInjection
open scoped Classical ENNReal

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f

variable (i : Fin ((A I f).copies.count n)) (L : V19InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

/-- Run the same fixed-tape suffix and branch-two reflection, retaining its
word on every successful outcome. This read does not take a list. -/
def read (tape : Tape (A I f) n) (m : Option (Saved D)) :
    PMF (Option (Bits (F.width n))) :=
  (V19OrderedFresh.unfilteredTerminal I f D R n i tape m).bind
    (V19ForcedCertificate.reflectedWords I f C R n i L negate positive)

def unseen {W : ℕ} (slots : Slots F n W) (x : Bits (F.width n)) : Bool :=
  decide (x ∉ V19RecordedSecond.savedWords n slots)

/-- Screening only changes the final classical report. Reflections and
continuation aborts retain their original weights. -/
theorem physicalRead_eq_filter {W : ℕ} (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (tape : Tape (A I f) n) (m : Option (Saved D)) :
    V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape m =
      (read I f D R n i L negate positive tape m).map
        (Option.filter (unseen n (m.elim (fun _ => none) (fun p => slots p.emission.memory i)))) := by
  simp only [V19OrderedFresh.physicalRead, read, PMF.map_bind]
  rfl

private theorem success_filter_le {Y : Type} (μ : PMF (Option Y)) (test : Y → Bool) :
    V19ForcedCertificate.success (μ.map (Option.filter test)) ≤ V19ForcedCertificate.success μ := by
  simp only [V19ForcedCertificate.success, PMF.map_comp, PMF.map_apply, Function.comp_def]
  apply ENNReal.tsum_le_tsum
  rintro (_ | y)
  · rfl
  · cases h : test y <;> simp [Option.filter, h]

theorem physicalRead_success_le {W : ℕ}
    (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (tape : Tape (A I f) n) (m : Option (Saved D)) :
    V19ForcedCertificate.success (V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape m) ≤
      V19ForcedCertificate.success (read I f D R n i L negate positive tape m) := by
  rw [physicalRead_eq_filter]
  exact success_filter_le _ _

/-- The list-free outcome effects act on the native post-mask register. -/
def effect (tape : Tape (A I f) n) (t : Transcript) (mask : Message)
    (c : C.Control) (x : Option (Bits (F.width n))) : Operator C.memory :=
  V19NativeTrial.postMaskEffect I f R n i L negate positive (W := 0) (fun _ => none) tape t mask c x

/-- The fixed-tape Born law holds for the unfiltered read, including the
failure atom. The idle premise is the native digest-emitter law. -/
theorem atom (tape : Tape (A I f) n) (m : Saved D)
    (idle : ∀ p : Row D, emit D (answerAt (A I f) n i) p =
      ((C.send (answerAt (A I f) n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) (x : Option (Bits (F.width n))) :
    ((read I f D R n i L negate positive tape (some m)) x).toReal =
      OpeningHybrid.born (effect I f (C := C) R n i L negate positive
        tape m.transcript m.emission.digest m.emission.control x) m.emission.state.density := by
  have h := V19NativeTrial.postMask_atom I f D R n i L negate positive tape m
    (W := 0) (fun _ _ _ => none) idle x
  rw [physicalRead_eq_filter] at h
  have identity : Option.filter (unseen (F := F) n (W := 0) (fun _ => none)) = id := by
    funext y
    cases y <;> simp [Option.filter, unseen, V19RecordedSecond.savedWords]
  rw [show (some m : Option (Saved D)).elim (fun _ : Fin 0 => (none : Option (Bits (F.width n))))
    (fun _ => fun _ => none) = (fun _ => none) from rfl, identity, PMF.map_id] at h
  exact h

private abbrev nativeRecorder (C : Circuit) : Recording C where
  Memory := Unit
  initial := ()
  capture := fun _ _ _ _ => V19ScheduledRecorder.idle ()

/-- Run the native read on a bare post-mask state. The tape is supplied by
the caller. The read needs neither a recorder nor its private memory. -/
def readAt (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (c : C.Control)
    (ρ : State C.memory) : PMF (Option (Bits (F.width n))) :=
  read I f (nativeRecorder C) R n i L negate positive tape (some ⟨t,⟨mask,c,ρ,()⟩⟩)

/-- The bare native read realizes each list-free outcome effect, including
the failure atom on an invalid key reply. -/
theorem readAt_atom (tape : Tape (A I f) n) (t : Transcript) (mask : Message)
    (c : C.Control) (ρ : State C.memory) (x : Option (Bits (F.width n))) :
    (readAt I f (C := C) R n i L negate positive tape t mask c ρ x).toReal =
      OpeningHybrid.born (effect I f (C := C) R n i L negate positive tape t mask c x) ρ.density := by
  apply atom I f (nativeRecorder C) R n i L negate positive tape ⟨t,⟨mask,c,ρ,()⟩⟩ _ x
  intro p
  change emitBefore (nativeRecorder C) (answerAt (A I f) n i) p = _
  unfold emitBefore
  change ((V19ScheduledRecorder.idle ()).run p.state).bind _ = _
  rw [V19ScheduledRecorder.idle_run, PMF.pure_bind]

/-- Once the digest emitter is the ordinary sender, the raw reflected
output depends only on the fixed tape and native post-mask state. -/
theorem read_eq_readAt (tape : Tape (A I f) n) (m : Saved D)
    (idle : ∀ p : Row D, emit D (answerAt (A I f) n i) p =
      ((C.send (answerAt (A I f) n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    read I f D R n i L negate positive tape (some m) =
      readAt I f (C := C) R n i L negate positive tape m.transcript m.emission.digest
        m.emission.control m.emission.state := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [atom I f D R n i L negate positive tape m idle x, readAt_atom]

/-- At an emitted mask, the captured list is applied only to the word
reported by the native continuation from that exact state. -/
theorem physicalRead_eq_readAt_filter {W : ℕ}
    (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (tape : Tape (A I f) n) (m : Saved D)
    (idle : ∀ p : Row D, emit D (answerAt (A I f) n i) p =
      ((C.send (answerAt (A I f) n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m) =
      (readAt I f (C := C) R n i L negate positive tape m.transcript m.emission.digest
        m.emission.control m.emission.state).map (Option.filter (unseen n (slots m.emission.memory i))) := by
  rw [physicalRead_eq_filter, read_eq_readAt I f D R n i L negate positive tape m idle]
  rfl

end
end OwfCommit.V19UnfilteredTrial
