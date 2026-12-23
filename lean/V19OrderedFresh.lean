import V19OrderedTarget
import V19ForcedCertificate
import V19RecordingTransfer

/-! Certify the forced second-branch read of the same frozen ordered run.
The list is the one saved after the actual mask and before the key. -/
namespace OwfCommit.V19OrderedFresh

open NativeSenderOpening TwoPhaseCommitment V19KeyInjection V19BranchExecution
open V19PrivateStopping V19OrderedArrival V19FirstHitContinuation V19PublicKey V19RecordedRun
open V19ForcedCertificate (success)
open scoped Classical ENNReal

noncomputable section

private theorem success_bind_le {X Y : Type} (μ : PMF X) {a b : X → PMF (Option Y)}
    (compare : ∀ x ∈ μ.support, success (a x) ≤ success (b x)) :
    success (μ.bind a) ≤ success (μ.bind b) := by
  simp only [success,PMF.map_bind,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases live : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (compare x live) zero_le
  · have zero : μ x = 0 := not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr live)
    simp [zero]

@[simp] private theorem success_none {Y : Type} : success (PMF.pure (none : Option Y)) = 0 := by
  simp [success,PMF.pure_map]

section Generic

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev Terminal := Native (C := C) (S I f) n R
variable (i : Fin ((S I f).copies.count n)) (choose : Predicate D (S I f) n)
  (active : Active (S I f) n) {W : ℕ} (slots : D.Memory → Fin ((S I f).copies.count n) → Slots F n W)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

private abbrev cut := V19PreKeyExecution.boundary (S I f) n i
private abbrev digest := answerAt (S I f) n i
private abbrev tail (start : Option (Terminal (C := C) I f R n)) :=
  suffix (S I f) n R (digest I f n i+1) start ((P I f R).rounds n-(digest I f n i+1))

private theorem complete_memory (tape : Tape (S I f) n) (saved : Saved D) (p : Row D)
    (live : complete D (S I f) n R tape (some saved) = some p) : p.memory = saved.emission.memory := by
  dsimp only [complete,answer] at live
  split at live
  · exact congrArg Row.memory (Option.some.inj live).symm
  · contradiction

private theorem search_agrees (tape : Tape (S I f) n) (p : Row D) (out : Option (Emission D))
    {h : V19RecordedFirstHit.Hit D (S I f) n} {q : Option (Terminal (C := C) I f R n)}
    (tagged : project D (S I f) n R tape i
      (V19RecordedFirstHit.search D (S I f) n R choose tape (digest I f n i) p active out) = some (h,q)) :
    q = V19RecordingTransfer.unfilteredPosition D (S I f) n R tape p out ∧ out = some h.emission := by
  cases out with
  | none => cases tagged
  | some e =>
    cases accepted : answer D n R p.transcript e (wire (S I f) n R tape p.transcript e.digest) with
    | none => simp [V19RecordedFirstHit.search,accepted,project,V19RecordedFirstHit.atCopy] at tagged
    | some row =>
      simp only [V19RecordedFirstHit.search,accepted,scheduled_answer] at tagged
      by_cases on : active i = true
      · simp only [on,ite_true] at tagged
        split at tagged
        · rename_i branch packet
          by_cases hit : branch = choose i p.transcript e.digest e.memory
          · simp [hit,project,V19RecordedFirstHit.atCopy,Option.filter,
              V19RecordedFirstHit.senderPosition] at tagged
            obtain ⟨sameMark,sameNative⟩ := tagged
            exact ⟨by simpa [V19RecordingTransfer.unfilteredPosition,accepted] using sameNative.symm,
              congrArg (fun m : V19RecordedFirstHit.Hit D (S I f) n => some m.emission) sameMark⟩
          · simp [hit,project,V19RecordedFirstHit.atCopy] at tagged
        · simp [project,V19RecordedFirstHit.atCopy] at tagged
      · simp [on,project,V19RecordedFirstHit.atCopy] at tagged

/-- Answer the saved mask and run the digest send and native suffix on its
actual posterior. No digest-hit condition is applied. -/
def unfilteredTerminal (tape : Tape (S I f) n) (saved : Option (Saved D)) : PMF (Option (Terminal (C := C) I f R n)) :=
  match complete D (S I f) n R tape saved with
  | none => PMF.pure none
  | some p => (emit D (digest I f n i) p).bind fun out =>
      tail I f R n i (V19RecordingTransfer.unfilteredPosition D (S I f) n R tape p out)

/-- Run the same physical branch-two reflection on every surviving row.
Keep its original weight when the measured word is absent from the saved list. -/
def physicalRead (tape : Tape (S I f) n) (saved : Option (Saved D)) : PMF (Option (Bits (F.width n))) :=
  (unfilteredTerminal I f D R n i tape saved).bind (V19ForcedCertificate.freshRead I f C R n i L negate positive
    (saved.elim (fun _ => none) (fun m => slots m.emission.memory i)))

def markedRead (tape : Tape (S I f) n) (saved : Option (Saved D)) : PMF (Option (Bits (F.width n))) :=
  (kernel D (S I f) n R choose active tape i saved).bind fun seen =>
    (V19RecordedSecond.measurement I f C R n i L negate positive
      (V19MarkedDraw.readSelected D (S I f) n R slots i tape seen)).words

private def finishMarked : Selected D (S I f) n R → PMF (Selected D (S I f) n R)
  | none => PMF.pure none
  | some (h,q) => (tail I f R n i q).map fun terminal => some (h,terminal)

/-- Restricting to a first mark can only reduce the fresh-word probability.
Where the mark is retained, both reads use the same accepted sender state. -/
theorem kernel_success_le (persist : DigestSlots D (S I f) n i slots)
    (tape : Tape (S I f) n) (saved : Option (Saved D)) :
    success (markedRead I f D R n i choose active slots L negate positive tape saved) ≤
      success (physicalRead I f D R n i slots L negate positive tape saved) := by
  cases saved with
  | none => simp [markedRead,V19MarkedDraw.readSelected,V19RecordedSecond.measurement,
      V19SenderUnlisted.measure,V19SenderUnlisted.skipped]
  | some saved =>
    have fact : kernel D (S I f) n R choose active tape i (some saved) =
        (arrival D (S I f) n R choose tape i active (complete D (S I f) n R tape (some saved))).bind
          (finishMarked I f D R n i) := by
      unfold kernel
      congr 1
      funext seen
      cases seen <;> rfl
    unfold markedRead physicalRead unfilteredTerminal
    rw [fact]
    cases exchange : complete D (S I f) n R tape (some saved) with
    | none => simp [arrival,V19RecordedFirstHit.advance,project,V19RecordedFirstHit.atCopy,
        finishMarked,V19MarkedDraw.readSelected,V19RecordedSecond.measurement,
        V19SenderUnlisted.measure,V19SenderUnlisted.skipped,PMF.pure_bind]
    | some p =>
      simp only [arrival,V19RecordedFirstHit.advance,PMF.map_comp,PMF.bind_map,PMF.bind_bind,Function.comp_def]
      apply success_bind_le
      intro out emitted
      cases tagged : project D (S I f) n R tape i
          (V19RecordedFirstHit.search D (S I f) n R choose tape (digest I f n i) p active out) with
      | none =>
        simp [finishMarked,V19MarkedDraw.readSelected,V19RecordedSecond.measurement,
          V19SenderUnlisted.measure,V19SenderUnlisted.skipped,PMF.pure_bind]
      | some pair =>
        obtain ⟨h,q⟩ := pair
        obtain ⟨samePosition,sameEmission⟩ := search_agrees I f D R n i choose active tape p out tagged
        have fromDigest : some h.emission ∈ (emit D (digest I f n i) p).support := sameEmission ▸ emitted
        have sameList : slots h.emission.memory i = slots saved.emission.memory i :=
          (persist p h.emission fromDigest).trans (congrArg (fun m => slots m i) (complete_memory I f D R n tape saved p exchange))
        simp only [finishMarked,PMF.bind_map,Function.comp_def,V19MarkedDraw.readSelected,Option.elim_some]
        rw [samePosition,sameList]
        exact success_bind_le _ (fun terminal _ => V19ForcedCertificate.row_success_le I f C R n i L negate positive
          (slots saved.emission.memory i) tape terminal)

/-- The actual forced word read, factored at the emitted mask. -/
theorem forced_words (normal : (S I f).normal n = true) :
    V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced D (S I f) n R choose active slots i true) =
    (PMF.uniformOfFintype (Coins (S I f) n i)).bind fun z =>
      let tape := force (S I f) n i true z
      ((pruned D (S I f) n R choose tape active).run (cut I f n i)).bind fun p =>
        (emission D (cut I f n i) p).bind (markedRead I f D R n i choose active slots L negate positive tape) := by
  unfold V19RecordedSecond.words
  rw [forced_draw D (S I f) n R choose active i slots normal true]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rfl

/-- Keep the physical post-mask state and perform the fresh-word continuation
on every branch-two digest. -/
def experiment : PMF (Option (Bits (F.width n))) :=
  (PMF.uniformOfFintype (Coins (S I f) n i)).bind fun z =>
    let tape := force (S I f) n i true z
    ((pruned D (S I f) n R choose tape active).run (cut I f n i)).bind fun p =>
      (emission D (cut I f n i) p).bind (physicalRead I f D R n i slots L negate positive tape)

theorem forced_success_le (normal : (S I f).normal n = true) (persist : DigestSlots D (S I f) n i slots) :
    success (V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced D (S I f) n R choose active slots i true)) ≤
    success (experiment I f D R n i choose active slots L negate positive) := by
  rw [forced_words I f D R n i choose active slots L negate positive normal,experiment]
  apply success_bind_le
  intro z _
  apply success_bind_le
  intro p _
  apply success_bind_le
  intro saved _
  exact kernel_success_le I f D R n i choose active slots L negate positive persist _ saved

/-- Every saved word is a concrete nonempty entry in the captured slots. -/
theorem mem_slots (s : Slots F n W) (word : Bits (F.width n)) :
    word ∈ V19RecordedSecond.savedWords n s ↔ ∃ l, s l = some word := by
  change word ∈ (List.ofFn s).filterMap id ↔ _
  constructor
  · intro member
    obtain ⟨item,present,read⟩ := List.mem_filterMap.mp member
    obtain ⟨l,entry⟩ := List.mem_ofFn.mp present
    exact ⟨l,entry.trans read⟩
  · rintro ⟨l,entry⟩
    exact List.mem_filterMap.mpr ⟨s l,List.mem_ofFn.mpr ⟨l,rfl⟩,entry⟩

/-- A successful marked read is fresh for the list on the saved mask itself,
since the same list is present at the eventual digest mark. -/
theorem saved_absent (persist : DigestSlots D (S I f) n i slots)
    (tape : Tape (S I f) n) {saved : Saved D} {word : Bits (F.width n)}
    (seen : some word ∈ (markedRead I f D R n i choose active slots L negate positive tape (some saved)).support) :
    ∀ l, slots saved.emission.memory i l ≠ some word := by
  unfold markedRead at seen
  obtain ⟨row,live,score⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases row with _ | ⟨mark,_ | p⟩
  · change some word ∈ (PMF.pure (none : Option (Bits (F.width n)))).support at score
    simp at score
  · change some word ∈ (PMF.pure (none : Option (Bits (F.width n)))).support at score
    simp at score
  · have agreed := kernel_slots D (S I f) n R choose active tape i slots persist
      (saved := saved) (h := mark) (terminal := some p) live
    obtain ⟨_,_,_,absent,_⟩ := V19SenderUnlisted.measured_fresh C L I.wire f R n i negate positive
      (fun _ => V19RecordedSecond.savedWords n (slots mark.emission.memory i)) score
    intro l eq
    apply absent
    exact (mem_slots n (slots mark.emission.memory i) word).2 ⟨l,by rw [agreed,eq]⟩

private theorem cast_key {a b : ℕ} (e : a = b) (x : Bits a) :
    NativeTrialCoupling.castWord e x = (Equiv.cast (congrArg Bits e)) x := by cases e; rfl

/-- A successful forced read certifies the parsed branch-two row, the
actual tape key and the absence of the word from every captured slot. -/
theorem forced_certificate (word : Bits (F.width n))
    (seen : some word ∈ (V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced D (S I f) n R choose active slots i true)).support) :
    ∃ (s : Slots F n W) (tape : Tape (S I f) n) (p : Terminal (C := C) I f R n)
      (row : V19SecondReadout.Row (S I f) R n i (localTest C (P I f R) n p)),
      (s,tape,some p) ∈ (V19MarkedDraw.forced D (S I f) n R choose active slots i true).support ∧
      V19SecondReadout.parse (S I f) R C n i p = some row ∧
      V19UnlistedOpening.publicWord row positive = some word ∧
      (∀ l, s l ≠ some word) ∧ F.targetHashGame.hash n (V19RecordedCollision.tapeKey I f n i tape) word = row.head.hash ∧
      row.head.key = ((S I f).setup n).key ((S I f).copies.receiverTape n tape i) := by
  unfold V19RecordedSecond.words at seen
  obtain ⟨⟨s,tape,_ | p⟩,live,read⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  · change some word ∈ (PMF.pure (none : Option (Bits (F.width n)))).support at read
    simp at read
  · obtain ⟨row,parsed,reported,absent,hash⟩ := V19SenderUnlisted.measured_fresh C L I.wire f R n i negate positive
      (fun _ => V19RecordedSecond.savedWords n s) read
    have asked := (V19MarkedDraw.forced_supported D (S I f) n R choose active slots i true live).1
    obtain ⟨sameTape,replies⟩ := V19MarkedDraw.fair_answered D (S I f) n R choose active slots i asked
    have header := row.header
    rw [← V19SenderUnlisted.parse_transcript C I.wire f R n i parsed] at header
    have key := V19SenderKey.header_key_of_replies C (S I f) n i R row.normal (p := p)
      (by rwa [sameTape]) header
    have nativeKey : V19UnlistedOpening.key row = V19RecordedCollision.tapeKey I f n i tape := by
      unfold V19UnlistedOpening.key V19RecordedCollision.tapeKey
      rw [cast_key,key,sameTape,layout_read]
    exact ⟨s,tape,p,row,live,parsed,reported,fun l eq => absent ((mem_slots n s word).2 ⟨l,eq⟩),
      nativeKey ▸ hash, sameTape ▸ key⟩

end Generic

section Physical

open ClassicalInteraction RecorderInstrument V19OrderedRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ) {W : ℕ} [NeZero W]
  {U Y Ω E B : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype B]
  (clock : SourceClock (S I f) n) (active : Active (S I f) n)
  (sourceInitial : Fin ((S I f).copies.count n) → U)
  (source : Fin ((S I f).copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (sourceSave : Fin ((S I f).copies.count n) → Y → U)
  (root : Fin ((S I f).copies.count n) → Transcript → Message → C.Control → U → Plan Ω E B C.memory)
  (decode : B → Option (Bits (F.width n)))

private abbrev recOp := V19OrderedRecorder.recording (F := F) (S I f) n (W := W) clock active
  sourceInitial source sourceSave root decode

variable (i : Fin ((S I f).copies.count n))

/-- A saved emission carries the physical stopped root outcome measured
on the original mask. Its list consists of the preceding successful trials. -/
theorem captured_list
    (p : Row (recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)))
    {saved : Saved (recOp I f C n clock active sourceInitial source sourceSave root decode (W := W))}
    (seen : some saved ∈ (V19OrderedTarget.maskEmission (F := F) (S I f) n (W := W) clock active
      sourceInitial source sourceSave root decode i (some p)).support) :
    ∃ (m : V19PostMaskCut.Masked C (Memory F (S I f) n W U)) (z : StoppedOutcome Ω E B W),
      some m ∈ (sourceSend (S I f) n clock active source sourceSave (cut I f n i) p.transcript (p.control,p.state) p.memory).support ∧
      saved.transcript = p.transcript ∧ saved.emission.digest = m.packet ∧
      (z,saved.emission.state) ∈ (V19RecorderInstrument.measured
        ((root i m.transcript m.packet m.control (m.memory.sources i)).liveStopped W) m.state).support ∧
      saved.emission.memory.lists i = V19RecorderInstrument.priorSlots decode z := by
  unfold V19OrderedTarget.maskEmission at seen
  obtain ⟨out,masked,read⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  cases out with
  | none => simp at read
  | some m =>
    obtain ⟨out,supported,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp read
    obtain rfl := Option.some.inj eq
    obtain ⟨z,actual,list,_,_⟩ := rootOperation_read (S I f) n root decode i m supported
    exact ⟨m,z,masked,rfl,rfl,actual,list⟩

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

private abbrev choose := V19OrderedTarget.choose n (W := W) (U := U) I f

/-- The physically forced reflection experiment using the ordered recorder's
actual source and post-mask root instruments. -/
def orderedExperiment : PMF (Option (Bits (F.width n))) :=
  let D := recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)
  (PMF.uniformOfFintype (Coins (S I f) n i)).bind fun z =>
    let tape := force (S I f) n i true z
    ((pruned D (S I f) n R (choose I f n (W := W) (U := U)) tape active).run (cut I f n i)).bind fun p =>
      (V19OrderedTarget.maskEmission (F := F) (S I f) n (W := W) clock active
        sourceInitial source sourceSave root decode i p).bind
          (physicalRead I f D R n i Memory.lists L negate positive tape)

/-- The actual forced marked word law uses the list saved by the physical
root operation on the emitted mask. -/
theorem ordered_forced_words (normal : (S I f).normal n = true) (enabled : active i = true) :
    let D := recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)
    V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced D (S I f) n R (choose I f n (W := W) (U := U)) active Memory.lists i true) =
    (PMF.uniformOfFintype (Coins (S I f) n i)).bind fun z =>
      let tape := force (S I f) n i true z
      ((pruned D (S I f) n R (choose I f n (W := W) (U := U)) tape active).run (cut I f n i)).bind fun p =>
        (V19OrderedTarget.maskEmission (F := F) (S I f) n (W := W) clock active
          sourceInitial source sourceSave root decode i p).bind
            (markedRead I f D R n i (choose I f n (W := W) (U := U)) active Memory.lists L negate positive tape) := by
  have law := forced_words I f (recOp I f C n clock active sourceInitial source sourceSave root decode (W := W))
    R n i (choose I f n (W := W) (U := U)) active Memory.lists L negate positive normal
  rw [V19OrderedTarget.emission_at_mask (F := F) (S I f) n (W := W) clock active
    sourceInitial source sourceSave root decode i enabled] at law
  exact law

/-- The forced marked fresh-word success is bounded by the corresponding
physical word experiment on the same post-mask state and saved list. -/
theorem ordered_forced_success_le (normal : (S I f).normal n = true) (enabled : active i = true) :
    let D := recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)
    success (V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced D (S I f) n R (choose I f n (W := W) (U := U)) active Memory.lists i true)) ≤
    success (orderedExperiment I f C R n (W := W) clock active sourceInitial source sourceSave root decode i L negate positive) := by
  dsimp only
  have physical := forced_success_le I f (recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)) R n i
    (choose I f n (W := W) (U := U)) active Memory.lists L negate positive normal
    (V19OrderedTarget.digestSlots (F := F) (S I f) n (W := W) clock active sourceInitial source sourceSave root decode i)
  unfold experiment at physical
  rw [V19OrderedTarget.emission_at_mask (F := F) (S I f) n (W := W) clock active
    sourceInitial source sourceSave root decode i enabled] at physical
  exact physical

/-- A word returned by the actual forced marked run has a supported
post-mask root history, and every earlier slot in that history misses it. -/
theorem ordered_forced_capture (normal : (S I f).normal n = true) (enabled : active i = true)
    {word : Bits (F.width n)} :
    let D := recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)
    some word ∈ (V19RecordedSecond.words I f C R n i L negate positive
      (V19MarkedDraw.forced D (S I f) n R (choose I f n (W := W) (U := U)) active Memory.lists i true)).support →
    ∃ (tape : Tape (S I f) n) (p : Row D) (saved : Saved D) (z : StoppedOutcome Ω E B W),
      some p ∈ ((pruned D (S I f) n R (choose I f n (W := W) (U := U)) tape active).run (cut I f n i)).support ∧
      some saved ∈ (V19OrderedTarget.maskEmission (F := F) (S I f) n (W := W) clock active
        sourceInitial source sourceSave root decode i (some p)).support ∧
      saved.emission.memory.lists i = V19RecorderInstrument.priorSlots decode z ∧
      ∀ l, V19RecorderInstrument.priorSlots decode z l ≠ some word := by
  dsimp only
  intro seen
  have law := ordered_forced_words I f C R n (W := W) clock active sourceInitial source sourceSave root decode i L negate positive normal enabled
  dsimp only at law
  rw [law] at seen
  obtain ⟨coins,_,withTape⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨p,reached,afterPrefix⟩ := (PMF.mem_support_bind_iff _ _ _).mp withTape
  obtain ⟨saved,captured,wordRead⟩ := (PMF.mem_support_bind_iff _ _ _).mp afterPrefix
  cases saved with
  | none => simp [markedRead,V19MarkedDraw.readSelected,V19RecordedSecond.measurement,
      V19SenderUnlisted.measure,V19SenderUnlisted.skipped] at wordRead
  | some saved =>
    cases p with
    | none => simp [V19OrderedTarget.maskEmission] at captured
    | some p =>
      obtain ⟨_,z,_,_,_,_,list⟩ := captured_list I f C n clock active sourceInitial source sourceSave root decode i p captured
      have persist := V19OrderedTarget.digestSlots (F := F) (S I f) n (W := W) clock active
        sourceInitial source sourceSave root decode i
      have absent := saved_absent I f (recOp I f C n clock active sourceInitial source sourceSave root decode (W := W)) R n i
        (choose I f n (W := W) (U := U)) active Memory.lists L negate positive
        persist (force (S I f) n i true coins) (saved := saved) wordRead
      exact ⟨_,p,saved,z,reached,captured,list,by simpa only [← list] using absent⟩

end Physical

end
end OwfCommit.V19OrderedFresh
