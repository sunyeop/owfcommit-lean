import V19PendingArrival

/-! Compare the marked fresh-word read with a physical continuation that
keeps every public-valid branch-two row of the same captured experiment. -/
namespace OwfCommit.V19ForcedCertificate

open NativeSenderOpening ProverInstruments RecorderInstrument TwoPhaseCommitment
open V19BranchExecution V19KeyInjection V19PrivateStopping V19FirstHitContinuation V19PublicKey
open V19PendingArrival V19RecordedRun V19InstrumentReflection
open scoped Classical ENNReal

noncomputable section

/-- Probability that the physical read reports a word. -/
def success {Y : Type} (μ : PMF (Option Y)) : ℝ≥0∞ := (μ.map Option.isSome) true

private theorem success_bind_le {X Y : Type} (μ : PMF X) {left right : X → PMF (Option Y)}
    (pointwise : ∀ x ∈ μ.support, success (left x) ≤ success (right x)) :
    success (μ.bind left) ≤ success (μ.bind right) := by
  simp only [success,PMF.map_bind,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases live : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (pointwise x live) zero_le
  · have zero : μ x = 0 := not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr live)
    simp [zero]

@[simp] private theorem success_none {Y : Type} : success (PMF.pure (none : Option Y)) = 0 := by
  simp [success,PMF.pure_map]

section Exchange

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

private def native (tape : Tape A n) (p : Option (Row D)) : Option (Native (C := C) A n R) :=
  p.map fun q => ⟨tape,q.transcript,q.control,q.state⟩

private def accepted (tape : Tape A n) (p : Row D) (out : Option (Emission D)) : Option (Row D) :=
  out.bind fun e => answer D n R p.transcript e (wire A n R tape p.transcript e.digest)

private theorem send_is_emit (tape : Tape A n) (j : ℕ) (p : Row D) :
    sendOnly D A n R tape j (some p) = (emitOnly D j p).map (accepted D A n R tape p) := by
  simp only [sendOnly]
  congr 1
  funext out
  cases out <;> rfl

private theorem emitter_keeps_memory (j : ℕ) (p : Row D) {e : Emission D}
    (seen : some e ∈ (emitOnly D j p).support) : e.memory = p.memory := by
  obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  rcases out with _ | ⟨m,c,s⟩
  · cases read
  · exact congrArg Emission.memory (Option.some.inj read).symm

private theorem send_keeps_memory (tape : Tape A n) (j : ℕ) (p q : Row D)
    (seen : some q ∈ (sendOnly D A n R tape j (some p)).support) : q.memory = p.memory := by
  rw [send_is_emit D A n R tape j p] at seen
  obtain ⟨out,emit,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  cases out with
  | none => cases read
  | some e =>
    dsimp only [accepted,Option.bind_some,answer] at read
    split at read
    · obtain rfl := Option.some.inj read
      exact emitter_keeps_memory D j p emit
    · contradiction

private theorem search_agrees (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)
    (i : Fin (A.copies.count n)) (p : Row D) (out : Option (Emission D))
    {h : V19RecordedFirstHit.Hit D A n} {q : Option (Native (C := C) A n R)}
    (tagged : project D A n R tape i (V19RecordedFirstHit.search D A n R choose tape (answerAt A n i) p active out) =
      some (h,q)) : q = native D A n R tape (accepted D A n R tape p out) ∧ out = some h.emission := by
  cases out with
  | none => cases tagged
  | some e =>
    cases answerEq : answer D n R p.transcript e (wire A n R tape p.transcript e.digest) with
    | none => simp [V19RecordedFirstHit.search,answerEq,project,V19RecordedFirstHit.atCopy] at tagged
    | some row =>
      simp only [V19RecordedFirstHit.search,answerEq,scheduled_answer] at tagged
      by_cases on : active i = true
      · simp only [on,ite_true] at tagged
        split at tagged
        · rename_i b packet
          by_cases matchesDigest : b = choose i p.transcript e.digest e.memory
          · simp [matchesDigest,project,V19RecordedFirstHit.atCopy,Option.filter,
              V19RecordedFirstHit.senderPosition] at tagged
            obtain ⟨sameMark,sameNative⟩ := tagged
            exact ⟨by simpa [accepted,native,answerEq] using sameNative.symm,
              congrArg (fun m : V19RecordedFirstHit.Hit D A n => some m.emission) sameMark⟩
          · simp [matchesDigest,project,V19RecordedFirstHit.atCopy] at tagged
        · simp [project,V19RecordedFirstHit.atCopy] at tagged
      · simp [on,project,V19RecordedFirstHit.atCopy] at tagged

end Exchange

section Readout

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev Terminal := Native (C := C) (S I f) n R

variable (i : Fin ((S I f).copies.count n)) (L : Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- The physical branch-two readout before screening its reported word for
membership in the captured list. -/
def reflectedWords : Option (Terminal I f C R n) → PMF (Option (Bits (F.width n)))
  | none => PMF.pure none
  | some p => match V19SecondReadout.parse (S I f) R C n i p with
    | none => PMF.pure none
    | some row =>
      let physical := ofUnitary C (P I f R) n p negate (L.implement p.transcript p.control)
        (L.initialized p.transcript p.control)
      V19SenderUnlisted.wordLaw row physical.gates positive

variable {W : ℕ}

private def unseen (saved : Slots F n W) (word : Bits (F.width n)) : Bool :=
  decide (word ∉ V19RecordedSecond.savedWords n saved)

/-- Filter only the measured word, keeping its original reflected weight. -/
def freshRead (saved : Slots F n W) (terminal : Option (Terminal I f C R n)) :
    PMF (Option (Bits (F.width n))) :=
  (reflectedWords I f C R n i L negate positive terminal).map (Option.filter (unseen n saved))

theorem freshRead_absent (saved : Slots F n W) (terminal : Option (Terminal I f C R n))
    {word : Bits (F.width n)} (seen : some word ∈ (freshRead I f C R n i L negate positive saved terminal).support) :
    word ∉ V19RecordedSecond.savedWords n saved := by
  obtain ⟨out,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  cases out with
  | none => cases eq
  | some x =>
    by_cases fresh : x ∉ V19RecordedSecond.savedWords n saved
    · have same : x = word := by simpa [Option.filter,unseen,fresh] using eq
      simpa [same] using fresh
    · simp [Option.filter,unseen,fresh] at eq

private theorem success_filter {Y : Type} (μ : PMF (Option Y)) (test : Y → Bool)
    (pass : ∀ x, some x ∈ μ.support → test x = true) :
    success (μ.map (Option.filter test)) = success μ := by
  rw [success,PMF.map_comp,PMF.map_apply,success,PMF.map_apply]
  apply tsum_congr
  rintro (_ | x)
  · rfl
  · by_cases live : some x ∈ μ.support
    · simp [Function.comp_apply,Option.filter,pass x live]
    · have zero : μ (some x) = 0 := not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr live)
      simp [zero]

/-- On an unlisted-digest row both experiments measure the same word with
the same reflection. Dropping the earlier digest filter can only add mass. -/
theorem row_success_le (saved : Slots F n W) (tape : Tape (S I f) n) (terminal : Option (Terminal I f C R n)) :
    success (V19RecordedSecond.measurement I f C R n i L negate positive (saved,tape,terminal)).words ≤
      success (freshRead I f C R n i L negate positive saved terminal) := by
  cases terminal with
  | none => simp [V19RecordedSecond.measurement,V19SenderUnlisted.measure,V19SenderUnlisted.skipped]
  | some p =>
    cases parsed : V19SecondReadout.parse (S I f) R C n i p with
    | none => simp [V19RecordedSecond.measurement,V19SenderUnlisted.measure,V19SenderUnlisted.skipped,parsed]
    | some row =>
      by_cases unlisted : V19UnlistedOpening.unlistedDigest row (V19RecordedSecond.savedWords n saved)
      · simp only [V19RecordedSecond.measurement,V19SenderUnlisted.measure,parsed,V19SenderUnlisted.beforeKey,
          unlisted,ite_true,freshRead,reflectedWords]
        rw [success_filter]
        intro x live
        exact decide_eq_true ((V19SenderUnlisted.wordLaw_fresh row _ positive unlisted live).2.1)
      · simp [V19RecordedSecond.measurement,V19SenderUnlisted.measure,V19SenderUnlisted.skipped,parsed,
          V19SenderUnlisted.beforeKey,unlisted]

end Readout

section Cut

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ) (i : Fin ((S I f).copies.count n))
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) {W : ℕ} [NeZero W]
variable {Ω E B : Type} [Fintype Ω] [Fintype E] [Fintype B]
  (plan : Fin ((S I f).copies.count n) → Transcript → C.Control → Plan Ω E B C.memory)
  (decode : B → Option (Bits (F.width n))) (active : Active (S I f) n)

private abbrev recordOp := V19ScheduledRecorder.selectedRecording (W := W) (S I f) n plan decode active
private abbrev Post := Saved (W := W) (S I f) n plan decode active
variable (choose : Predicate (recordOp I f C n plan decode active (W := W)) (S I f) n)

private abbrev countAfter := (P I f R).rounds n-(answerAt (S I f) n i+1)

private def afterDigest (tape : Tape (S I f) n) (p : Option (Post I f C n plan decode active (W := W))) :
    PMF (Option (Terminal I f C R n)) :=
  (sendOnly _ (S I f) n R tape (answerAt (S I f) n i) p).bind fun q =>
    suffix (S I f) n R (answerAt (S I f) n i+1) (native _ (S I f) n R tape q) (countAfter I f R n i)

/-- The ordinary mask/key and digest/branch exchanges followed by the
original native sender suffix on the same posterior. -/
def unfilteredTerminal (tape : Tape (S I f) n) (saved : Option (Post I f C n plan decode active (W := W))) :
    PMF (Option (Terminal I f C R n)) :=
  (sendOnly _ (S I f) n R tape (V19PreKeyExecution.boundary (S I f) n i) saved).bind
    (afterDigest I f C R n i plan decode active tape)

private def capturedSlots (saved : Option (Post I f C n plan decode active (W := W))) : Slots F n W :=
  saved.elim (fun _ => none) (fun p => p.memory i)

/-- A single physical forced continuation from the saved capture, including
the measured-word freshness test. -/
def physicalRead (tape : Tape (S I f) n) (saved : Option (Post I f C n plan decode active (W := W))) :
    PMF (Option (Bits (F.width n))) :=
  (unfilteredTerminal I f C R n i plan decode active tape saved).bind
    (freshRead I f C R n i L negate positive (capturedSlots I f C n i plan decode active saved))

theorem physicalRead_absent (tape : Tape (S I f) n) (saved : Post I f C n plan decode active (W := W))
    {word : Bits (F.width n)}
    (seen : some word ∈ (physicalRead I f C R n i L negate positive plan decode active tape (some saved)).support) :
    word ∉ V19RecordedSecond.savedWords n (saved.memory i) := by
  obtain ⟨terminal,_,read⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  exact freshRead_absent I f C R n i L negate positive (saved.memory i) terminal read

/-- Read the marked branch-two word on the same saved capture. -/
def markedRead (tape : Tape (S I f) n) (state : Option (Post I f C n plan decode active (W := W))) :
    PMF (Option (Bits (F.width n))) :=
  (kernel (S I f) n plan decode active R choose tape i state).bind fun seen =>
    (V19RecordedSecond.measurement I f C R n i L negate positive
      (V19MarkedDraw.readSelected (recordOp I f C n plan decode active (W := W)) (S I f) n R (fun memory j => memory j) i tape seen)).words

/-- Condition on the same captured posterior and tape. The live marked
branch uses the same accepted digest row, terminal posterior, and reflection. -/
theorem kernel_success_le (tape : Tape (S I f) n)
    (saved : Option (Post I f C n plan decode active (W := W))) :
    success (markedRead I f C R n i L negate positive plan decode active choose tape saved) ≤
      success (physicalRead I f C R n i L negate positive plan decode active tape saved) := by
  cases saved with
  | none =>
    simp [markedRead,V19MarkedDraw.readSelected,V19RecordedSecond.measurement,V19SenderUnlisted.measure,
      V19SenderUnlisted.skipped]
  | some saved =>
    unfold markedRead physicalRead unfilteredTerminal kernel
    simp only [PMF.bind_bind]
    apply success_bind_le
    intro p afterMask
    cases p with
    | none =>
      simp [arrival,V19RecordedFirstHit.advance,project,V19RecordedFirstHit.atCopy,
        V19MarkedDraw.readSelected,V19RecordedSecond.measurement,V19SenderUnlisted.measure,
        V19SenderUnlisted.skipped,PMF.pure_map,PMF.pure_bind]
    | some p =>
      unfold arrival
      simp only [V19RecordedFirstHit.advance,emit_digest,PMF.map_comp,PMF.bind_map,Function.comp_def]
      unfold afterDigest
      rw [send_is_emit]
      simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def]
      apply success_bind_le
      intro out emitted
      cases tagged : project _ (S I f) n R tape i
          (V19RecordedFirstHit.search _ (S I f) n R choose tape (answerAt (S I f) n i) p active out) with
      | none =>
        simp [V19MarkedDraw.readSelected,V19RecordedSecond.measurement,V19SenderUnlisted.measure,
          V19SenderUnlisted.skipped,PMF.pure_bind]
      | some row =>
        obtain ⟨h,q⟩ := row
        obtain ⟨samePosition,sameEmission⟩ := search_agrees _ (S I f) n R choose active tape i p out tagged
        have source : some h.emission ∈ (emitOnly _ (answerAt (S I f) n i) p).support := sameEmission ▸ emitted
        have list : h.emission.memory i = saved.memory i := congrArg (fun m => m i)
          ((emitter_keeps_memory _ _ p source).trans
            (send_keeps_memory _ (S I f) n R tape _ saved p afterMask))
        simp only [PMF.bind_map,Function.comp_def,V19MarkedDraw.readSelected,capturedSlots,Option.elim_some]
        rw [samePosition,list]
        exact success_bind_le _ fun terminal _ => row_success_le I f C R n i L negate positive (saved.memory i) tape terminal

/-- The unfiltered branch-two experiment first draws the actual pending
prefix and takes its physical pre-key measurement. -/
def experiment : PMF (Option (Bits (F.width n))) :=
  (PMF.uniformOfFintype (Coins (S I f) n i)).bind fun z =>
    let tape := force (S I f) n i true z
    ((pruned (recordOp I f C n plan decode active (W := W)) (S I f) n R choose tape active).run
      (V19PreKeyExecution.boundary (S I f) n i)).bind fun p =>
        (capture (W := W) (S I f) n plan decode active i p).bind
          (physicalRead I f C R n i L negate positive plan decode active tape)

/-- The actual forced marked word success is bounded by the physical
unfiltered read from exactly the same captured pending state. -/
theorem forced_success_le (normal : (S I f).normal n = true) (eligible : active i = true) :
    success (V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced (recordOp I f C n plan decode active (W := W)) (S I f) n R choose active
        (F := F) (fun memory j => memory j) i true)) ≤
      success (experiment I f C R n i L negate positive plan decode active choose) := by
  unfold V19RecordedSecond.words experiment
  rw [forced_draw (S I f) n plan decode active R choose i normal eligible true]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply success_bind_le
  intro coins _
  apply success_bind_le
  intro p _
  apply success_bind_le
  intro saved _
  exact kernel_success_le I f C R n i L negate positive plan decode active choose
    (force (S I f) n i true coins) saved

end Cut

end
end OwfCommit.V19ForcedCertificate
