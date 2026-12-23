import V19MarkedDraw
import V19ScheduledRecorder

/-! Factor the frozen first-hit experiment at the selected pre-key capture.
The saved recorder state is reused by the mask, digest and native suffix. -/
namespace OwfCommit.V19PendingArrival

open NativeSenderOpening PrefixExecution ProverInstruments RecorderInstrument TwoPhaseCommitment
open V19BranchExecution V19KeyInjection V19PrivateStopping V19ScheduledRecorder V19FirstHitContinuation
open V19RecordedFirstHit (Hit advance atCopy search)
open scoped Classical

noncomputable section

section Exchange

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

/-- Call the original sender on its current posterior and attach the private
lists to the observed result. -/
def emitOnly (j : ℕ) (p : Row D) : PMF (Option (Emission D)) :=
  ((C.send j p.transcript p.control).run p.state).map fun o =>
    o.map fun (m,c,s) => ⟨m,c,s,p.memory⟩

private def replyOnly (tape : Tape A n) (t : Transcript) : Option (Emission D) → Option (Row D)
  | none => none
  | some e => answer D n R t e (wire A n R tape t e.digest)

/-- Complete one native sender exchange with its actual receiver reply. -/
def sendOnly (tape : Tape A n) (j : ℕ) : Option (Row D) → PMF (Option (Row D))
  | none => PMF.pure none
  | some p => (emitOnly D j p).map (replyOnly D A n R tape p.transcript)

private theorem emission_memory (j : ℕ) (p : Row D) {e : Emission D}
    (seen : some e ∈ (emitOnly D j p).support) : e.memory = p.memory := by
  obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  rcases out with _ | ⟨m,c,s⟩
  · cases read
  · exact congrArg Emission.memory (Option.some.inj read).symm

private theorem send_memory (tape : Tape A n) (j : ℕ) (saved : Row D) {p : Row D}
    (seen : some p ∈ (sendOnly D A n R tape j (some saved)).support) : p.memory = saved.memory := by
  obtain ⟨out,emitted,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  cases out with
  | none => cases read
  | some e =>
    change answer D n R saved.transcript e (wire A n R tape saved.transcript e.digest) = some p at read
    unfold answer at read
    dsimp only at read
    split at read
    · obtain rfl := Option.some.inj read
      exact emission_memory D j saved emitted
    · contradiction

private theorem key_ne_answer (i k : Fin (A.copies.count n)) :
    V19PreKeyExecution.boundary A n i ≠ answerAt A n k := by
  intro equal
  change i.val*A.copies.span n + A.firstRounds n = k.val*A.copies.span n + A.firstRounds n+1 at equal
  by_cases early : i.val ≤ k.val
  · have offset := Nat.mul_le_mul_right (A.copies.span n) early
    omega
  · have offset := Nat.mul_le_mul_right (A.copies.span n) (show k.val+1 ≤ i.val by omega)
    rw [Nat.succ_mul] at offset
    have space : 1 < A.copies.span n := by
      change 1 < A.firstRounds n+3+A.secondRounds n+1
      omega
    omega

private theorem no_answer_at_key (i : Fin (A.copies.count n)) :
    scheduled A n (V19PreKeyExecution.boundary A n i) = none := by
  cases here : scheduled A n (V19PreKeyExecution.boundary A n i) with
  | none => rfl
  | some k => exact (key_ne_answer A n i k (scheduled_some A n here).symm).elim

private theorem no_capture_at_answer (i : Fin (A.copies.count n)) :
    scheduled A n (answerAt A n i + 1) = none := by
  cases here : scheduled A n (answerAt A n i + 1) with
  | none => rfl
  | some k => exact (key_ne_answer A n k i (Nat.succ.inj (scheduled_some A n here))).elim

end Exchange

section Cut

variable {F : NativeTargetHash.Family} {C : Circuit} (A : Schedule) (n : ℕ) {W : ℕ} [NeZero W]
variable {Ω E L : Type} [Fintype Ω] [Fintype E] [Fintype L]
variable (plan : Fin (A.copies.count n) → Transcript → C.Control → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n))) (active : Active A n)

private abbrev D := selectedRecording (W := W) A n plan decode active

/-- The live record contains the prefix transcript, exact private posterior,
and the per-copy slots. The selected list is `saved.memory i`. -/
abbrev Saved := Row (D (W := W) A n plan decode active)

/-- Sample the selected physical stopped measurement before the key reply. -/
def capture (i : Fin (A.copies.count n)) : Option (Saved (W := W) A n plan decode active) →
    PMF (Option (Saved (W := W) A n plan decode active))
  | none => PMF.pure none
  | some p => ((single (W := W) A n plan decode i).write p.transcript (p.control,p.state)).map fun out =>
      some ⟨p.transcript,p.control,out.2.2,Function.update p.memory i out.1⟩

variable (R : PublicStop.Rule) (choose : Predicate (D (W := W) A n plan decode active) A n)
variable (tape : Tape A n) (i : Fin (A.copies.count n))

/-- At the digest tick the original sender acts on the state after the key
reply. Its saved lists are still the lists recorded at the pre-key cut. -/
theorem emit_digest (p : Saved (W := W) A n plan decode active) :
    emit (D (W := W) A n plan decode active) (answerAt A n i) p = emitOnly _ (answerAt A n i) p := by
  let base := recording (W := W) A n plan decode
  have same : (D (W := W) A n plan decode active).capture (answerAt A n i) p.transcript p.control p.memory =
      base.capture (answerAt A n i) p.transcript p.control p.memory := by
    simp [D,selectedRecording,base,recording,no_capture_at_answer A n i,Option.any]
  have off (k : Fin (A.copies.count n)) : answerAt A n i ≠ V19PreKeyExecution.boundary A n k :=
    Ne.symm (key_ne_answer A n k i)
  rw [emit_of_no_post _ rfl,emitBefore,same,capture_off A n plan decode _ off,PMF.pure_bind]
  rfl

/-- At the selected pre-key tick the pending exchange first captures, then
sends the mask and applies the real receiver reply. -/
theorem pending_exchange (eligible : active i = true) (p : Option (Saved (W := W) A n plan decode active)) :
    (pruned (D (W := W) A n plan decode active) A n R choose tape active).advance
      (V19PreKeyExecution.boundary A n i) p =
      (capture (W := W) A n plan decode active i p).bind
        (sendOnly (D (W := W) A n plan decode active) A n R tape (V19PreKeyExecution.boundary A n i)) := by
  cases p with
  | none => simp [Process.advance,capture,sendOnly,PMF.pure_bind]
  | some p =>
    let j := V19PreKeyExecution.boundary A n i
    have read : (fun out => keep _ (next _ A n R choose tape j p out active)) =
        replyOnly _ A n R tape p.transcript := by
      funext out
      cases out with
      | none => rfl
      | some e =>
        cases accepted : answer (D (W := W) A n plan decode active) n R p.transcript e
            (wire A n R tape p.transcript e.digest) <;>
          simp [next,replyOnly,keep,gate,j,no_answer_at_key A n i,accepted]
    simp only [Process.advance,pruned]
    rw [read,emit_of_no_post _ rfl,emitBefore,selected_capture A n plan decode active i,ite_eq_left eligible,PMF.bind_map,PMF.map_bind]
    simp only [capture,sendOnly,emitOnly,PMF.bind_map,PMF.map_comp,Function.comp_def]

/-- Continue the saved state on the chosen receiver tape. The same kernel
serves every slot target and every forced wire branch. -/
def kernel (saved : Option (Saved (W := W) A n plan decode active)) :
    PMF (Selected (D (W := W) A n plan decode active) A n R) :=
  (sendOnly _ A n R tape (V19PreKeyExecution.boundary A n i) saved).bind fun p =>
    (arrival _ A n R choose tape i active p).bind fun seen =>
      match seen with
      | none => PMF.pure none
      | some (h,q) =>
        (suffix A n R (answerAt A n i+1) q
          ((R.protocol A.copies.protocol).rounds n-(answerAt A n i+1))).map fun terminal => some (h,terminal)

@[simp] theorem kernel_none : kernel (W := W) A n plan decode active R choose tape i none = PMF.pure none := by
  simp [kernel,sendOnly,arrival,advance,project,atCopy,PMF.pure_bind]

private theorem arrival_memory (p : Saved (W := W) A n plan decode active)
    {h : Hit (D (W := W) A n plan decode active) A n} {q : Option (Native (C := C) A n R)}
    (seen : some (h,q) ∈ (arrival _ A n R choose tape i active (some p)).support) :
    h.emission.memory = p.memory := by
  simp only [arrival,advance,emit_digest A n plan decode active i,PMF.map_comp] at seen
  obtain ⟨out,emitted,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  have marked : (search _ A n R choose tape (answerAt A n i) p active out).firstHit = some h := by
    change project _ A n R tape i (search _ A n R choose tape (answerAt A n i) p active out) = some (h,q) at read
    simp [project,atCopy] at read
    exact read.1.1
  cases out with
  | none => cases marked
  | some e =>
    have same : h.emission = e := by
      simp only [search,scheduled_answer] at marked
      split at marked
      · contradiction
      · split at marked
        · split at marked
          · split at marked
            · exact congrArg Hit.emission (Option.some.inj marked).symm
            · contradiction
          · contradiction
        · contradiction
    rw [same]
    exact emission_memory _ _ _ emitted

/-- Every selected terminal mark carries the saved physical list, regardless
of the subsequent receiver branch or whether the native sender aborts. -/
theorem kernel_slots {saved : Saved (W := W) A n plan decode active}
    {h : Hit (D (W := W) A n plan decode active) A n} {terminal : Option (Native (C := C) A n R)}
    (seen : some (h,terminal) ∈ (kernel A n plan decode active R choose tape i (some saved)).support) :
    h.emission.memory i = saved.memory i := by
  unfold kernel at seen
  obtain ⟨p,afterMask,supported⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨found,afterDigest,continued⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
  cases found with
  | none => simp at continued
  | some row =>
    obtain ⟨q,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp continued
    have same : row.1 = h := congrArg Prod.fst (Option.some.inj read)
    obtain ⟨h',start⟩ := row
    change h' = h at same
    subst h'
    cases p with
    | none => simp [arrival,advance,project,atCopy,PMF.pure_map] at afterDigest
    | some p =>
      rw [arrival_memory A n plan decode active R choose tape i p afterDigest,
        send_memory _ A n R tape _ saved afterMask]

private theorem answer_fits (normal : A.normal n = true) :
    answerAt A n i+1 ≤ (R.protocol A.copies.protocol).rounds n := by
  have rounds : (R.protocol A.copies.protocol).rounds n = A.copies.count n*A.copies.span n := by
    change (if A.normal n then A.copies.count n*A.copies.span n else 1) = _
    simp [normal]
  rw [rounds]
  have slot : (i.val+1)*A.copies.span n ≤ A.copies.count n*A.copies.span n := Nat.mul_le_mul_right _ i.isLt
  refine le_trans ?_ slot
  change i.val*A.copies.span n + A.firstRounds n + 1 + 1 ≤ _
  rw [Nat.succ_mul]
  have room : A.firstRounds n+2 ≤ A.copies.span n := by
    change A.firstRounds n+2 ≤ A.firstRounds n+3+A.secondRounds n+1
    omega
  omega

/-- The selected mark and native terminal state factor at the physical
capture, for any fixed tape including a forced receiver branch. -/
theorem fixed_atCut (normal : A.normal n = true) (eligible : active i = true) :
    (V19RecordedFirstHit.run (D (W := W) A n plan decode active) A n R choose tape
      ((R.protocol A.copies.protocol).rounds n) active).map (project _ A n R tape i) =
      ((pruned (D (W := W) A n plan decode active) A n R choose tape active).run
        (V19PreKeyExecution.boundary A n i)).bind fun p =>
          (capture (W := W) A n plan decode active i p).bind (kernel A n plan decode active R choose tape i) := by
  let later := (R.protocol A.copies.protocol).rounds n - (answerAt A n i+1)
  have fact := V19FirstHitContinuation.fixedTape _ A n R choose tape i active later
  have count : answerAt A n i+1+later = (R.protocol A.copies.protocol).rounds n :=
    Nat.add_sub_of_le (answer_fits A n R i normal)
  rw [count] at fact
  rw [fact]
  have cut : ((pruned (D (W := W) A n plan decode active) A n R choose tape active).run (answerAt A n i)) =
      ((pruned _ A n R choose tape active).run (V19PreKeyExecution.boundary A n i)).bind
        (fun p => (capture (W := W) A n plan decode active i p).bind
          (sendOnly _ A n R tape (V19PreKeyExecution.boundary A n i))) := by
    change ((pruned _ A n R choose tape active).run (V19PreKeyExecution.boundary A n i+1)) = _
    rw [Process.run]
    exact congrArg (((pruned _ A n R choose tape active).run (V19PreKeyExecution.boundary A n i)).bind)
      (funext (pending_exchange A n plan decode active R choose tape i eligible))
  rw [cut]
  simp only [PMF.bind_bind]
  congr 1
  funext p
  congr 1
  funext saved
  rw [kernel]
  congr 1
  funext before
  congr 1
  funext seen
  cases seen <;> rfl

/-- Under the fair tape, the frozen run has the joint law of the pre-key
capture, its original tape and the selected mark with its terminal state. -/
theorem fair_atCut (normal : A.normal n = true) (eligible : active i = true) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun r =>
      (V19RecordedFirstHit.run (D (W := W) A n plan decode active) A n R choose r
        ((R.protocol A.copies.protocol).rounds n) active).map (fun s => (r,project _ A n R r i s))) =
      (PMF.uniformOfFintype (Tape A n)).bind fun r =>
        ((pruned (D (W := W) A n plan decode active) A n R choose r active).run
          (V19PreKeyExecution.boundary A n i)).bind fun p =>
            (capture (W := W) A n plan decode active i p).bind fun saved =>
              (kernel A n plan decode active R choose r i saved).map (r,·) := by
  congr 1
  funext r
  rw [show (fun s => (r,project (D (W := W) A n plan decode active) A n R r i s)) =
    (r,·) ∘ project (D (W := W) A n plan decode active) A n R r i from rfl,
    ← PMF.map_comp,fixed_atCut A n plan decode active R choose r i normal eligible]
  simp only [PMF.map_bind]

theorem fixed_draw (normal : A.normal n = true) (eligible : active i = true) :
    V19MarkedDraw.fixed (D (W := W) A n plan decode active) A n R choose active (F := F)
      (fun memory j => memory j) i tape =
      ((pruned (D (W := W) A n plan decode active) A n R choose tape active).run
        (V19PreKeyExecution.boundary A n i)).bind fun p =>
          (capture (W := W) A n plan decode active i p).bind fun saved =>
            (kernel A n plan decode active R choose tape i saved).map
              (V19MarkedDraw.readSelected (D (W := W) A n plan decode active) A n R (fun memory j => memory j) i tape) := by
  rw [V19MarkedDraw.fixed]
  change ((V19RecordedFirstHit.run _ A n R choose tape ((R.protocol A.copies.protocol).rounds n) active).map
    (V19MarkedDraw.readSelected (D (W := W) A n plan decode active) A n R (fun memory j => memory j) i tape ∘
      project _ A n R tape i)) = _
  rw [← PMF.map_comp,fixed_atCut A n plan decode active R choose tape i normal eligible]
  simp only [PMF.map_bind]

/-- The three-field opening draw is exactly the pending capture experiment
under the fair receiver tape. -/
theorem fair_draw (normal : A.normal n = true) (eligible : active i = true) :
    V19MarkedDraw.fair (D (W := W) A n plan decode active) A n R choose active (F := F)
      (fun memory j => memory j) i =
      (PMF.uniformOfFintype (Tape A n)).bind fun r =>
        ((pruned (D (W := W) A n plan decode active) A n R choose r active).run
          (V19PreKeyExecution.boundary A n i)).bind fun p =>
            (capture (W := W) A n plan decode active i p).bind fun saved =>
              (kernel A n plan decode active R choose r i saved).map
                (V19MarkedDraw.readSelected (D (W := W) A n plan decode active) A n R (fun memory j => memory j) i r) := by
  unfold V19MarkedDraw.fair
  exact congrArg ((PMF.uniformOfFintype (Tape A n)).bind) (funext fun r =>
    fixed_draw A n plan decode active R choose r i normal eligible)

/-- The same capture and suffix also generate the opening draw when the
chosen copy's receiver reply is forced to either branch. -/
theorem forced_draw (normal : A.normal n = true) (eligible : active i = true) (branch : Bool) :
    V19MarkedDraw.forced (D (W := W) A n plan decode active) A n R choose active (F := F)
      (fun memory j => memory j) i branch =
      (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
        let r := force A n i branch z
        ((pruned (D (W := W) A n plan decode active) A n R choose r active).run
          (V19PreKeyExecution.boundary A n i)).bind fun p =>
            (capture (W := W) A n plan decode active i p).bind fun saved =>
              (kernel A n plan decode active R choose r i saved).map
                (V19MarkedDraw.readSelected (D (W := W) A n plan decode active) A n R (fun memory j => memory j) i r) := by
  unfold V19MarkedDraw.forced
  exact congrArg ((PMF.uniformOfFintype (Coins A n i)).bind) (funext fun z =>
    fixed_draw A n plan decode active R choose (force A n i branch z) i normal eligible)

end Cut

end
end OwfCommit.V19PendingArrival
