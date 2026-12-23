import V19PrivateStopping
import V19RecorderInstrument
import V19RecordedCollision

/-! Schedule the same finite stopped recorder just before the selected
historical key is published. The causal sender receives its posterior,
while each copy's saved list remains private. -/
namespace OwfCommit.V19ScheduledRecorder

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument TwoPhaseCommitment
open V19BranchExecution V19KeyInjection V19PrivateStopping V19PublicKey V19RecordedRun
open V19RecorderInstrument
open scoped Classical ENNReal

noncomputable section

section Capture

variable {Y Memory : Type} [Fintype Y] {m : ℕ}

/-- Report a finite physical instrument branch only to private memory. -/
abbrev captureAction (I : Instrument Y m) (save : Y → Memory) : Action Memory m where
  outcomes := Fintype.card Y
  instrument := {
    rank j := I.rank ((Fintype.equivFin Y).symm j)
    kraus j k := I.kraus ((Fintype.equivFin Y).symm j) k
    complete := ((Fintype.equivFin Y).symm.sum_comp
      (fun y => ∑ k, (I.kraus y k)ᴴ * I.kraus y k)).trans I.complete }
  report j := some ([],save ((Fintype.equivFin Y).symm j))

theorem captureAction_run (I : Instrument Y m) (save : Y → Memory) (ρ : State m) :
    (captureAction I save).run ρ = (measured I ρ).map (fun out => some ([],save out.1,out.2)) := by
  let e := Fintype.equivFin Y
  let op := captureAction I save
  change (op.outcomeLaw ρ).map (fun j => some ([],save (e.symm j),op.posterior ρ j)) =
    (((op.outcomeLaw ρ).map e.symm).map (fun y => (y,op.posterior ρ (e y)))).map
      (fun out => some ([],save out.1,out.2))
  simp only [PMF.map_comp, Function.comp_def, Equiv.apply_symm_apply]

/-- Leave the quantum state and the private memory unchanged. -/
abbrev idle (memory : Memory) : Action Memory m where
  outcomes := 1
  instrument := {rank _ := 1, kraus _ _ := 1, complete := by simp}
  report _ := some ([],memory)

omit [Fintype Y] in
theorem idle_run (memory : Memory) (ρ : State m) :
    (idle memory).run ρ = PMF.pure (some ([],memory,ρ)) := by
  have branch : (idle memory).branch ρ 0 = ρ.density := by
    change (∑ j : Fin 1, (1 : Operator m) * ρ.density * (1 : Operator m)ᴴ) = _
    simp
  have weight : (idle memory).weight ρ 0 = 1 := by
    simp [Action.weight, branch, ρ.normalized]
  have law : (idle memory).outcomeLaw ρ = PMF.pure 0 := by
    ext j
    have eq : j = 0 := Subsingleton.elim _ _
    subst j
    change ENNReal.ofReal ((idle memory).weight ρ 0) = _
    simp [weight]
  have post : (idle memory).posterior ρ 0 = ρ := by
    cases ρ
    simp [Action.posterior, weight, branch]
  rw [Action.run, law, PMF.pure_map, post]
  rfl

end Capture

section Schedule

variable {F : NativeTargetHash.Family} {C : Circuit} {W : ℕ} [NeZero W] (A : Schedule) (n : ℕ)
variable {Ω E L : Type} [Fintype Ω] [Fintype E] [Fintype L]

abbrev Lists (F : NativeTargetHash.Family) (A : Schedule) (n W : ℕ) :=
  Fin (A.copies.count n) → Slots F n W

variable (plan : Fin (A.copies.count n) → Transcript → C.Control → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n)))

/-- The same stopped instrument used by the single-copy reduction. Only the
quantum register changes; the saved list is kept separate from sender control. -/
def single (i : Fin (A.copies.count n)) : Recorder F C n W :=
  ofLiveStopped (plan i) decode fun _ c _ => c

/-- Capture on each pre-key tick and leave both registers alone elsewhere. -/
abbrev recording : Recording C where
  Memory := Lists F A n W
  initial := fun _ _ => none
  capture j t c memory := match scheduled A n (j+1) with
    | none => idle memory
    | some i => captureAction ((plan i t c).liveStopped W)
        (fun stop => Function.update memory i (priorSlots decode stop))

/-- Restrict recording to the copies used by a selected share. All other
ticks apply the identity to the sender register and the saved lists. -/
abbrev selectedRecording (active : Fin (A.copies.count n) → Bool) : Recording C :=
  { recording (W := W) A n plan decode with
    capture := fun j t c memory => if (scheduled A n (j+1)).any active then
      (recording (W := W) A n plan decode).capture j t c memory else idle memory }

theorem selected_idle (active : Fin (A.copies.count n) → Bool) (j : ℕ)
    (off : (scheduled A n (j+1)).any active = false) (p : Row (selectedRecording (W := W) A n plan decode active)) :
    ((selectedRecording (W := W) A n plan decode active).capture j p.transcript p.control p.memory).run p.state =
      PMF.pure (some ([],p.memory,p.state)) := by
  change ((if (scheduled A n (j+1)).any active then _ else idle p.memory).run p.state) = _
  rw [off,ite_eq_right (by decide)]
  exact idle_run p.memory p.state

theorem capture_at (i : Fin (A.copies.count n)) (t : Transcript) (c : C.Control)
    (memory : Lists F A n W) (ρ : State C.memory) :
    ((recording (W := W) A n plan decode).capture (V19PreKeyExecution.boundary A n i) t c memory).run ρ =
      (((single (W := W) A n plan decode i).write t (c,ρ)).map fun out =>
        some ([],Function.update memory i out.1,out.2.2)) := by
  change ((match scheduled A n (answerAt A n i) with
    | none => idle memory
    | some k => captureAction ((plan k t c).liveStopped W)
        (fun stop => Function.update memory k (priorSlots decode stop))).run ρ) = _
  rw [scheduled_answer, captureAction_run, single, ofLiveStopped, ofInstrument, PMF.map_comp]
  rfl

theorem capture_off (j : ℕ) (other : ∀ i, j ≠ V19PreKeyExecution.boundary A n i)
    (t : Transcript) (c : C.Control) (memory : Lists F A n W) (ρ : State C.memory) :
    ((recording (W := W) A n plan decode).capture j t c memory).run ρ = PMF.pure (some ([],memory,ρ)) := by
  change ((match scheduled A n (j+1) with
    | none => idle memory
    | some k => captureAction ((plan k t c).liveStopped W)
        (fun stop => Function.update memory k (priorSlots decode stop))).run ρ) = _
  cases here : scheduled A n (j+1) with
  | none => exact idle_run memory ρ
  | some k => exact (other k (Nat.succ.inj (scheduled_some A n here).symm)).elim

theorem selected_capture (active : Fin (A.copies.count n) → Bool) (i : Fin (A.copies.count n))
    (t : Transcript) (c : C.Control) (memory : Lists F A n W) (ρ : State C.memory) :
    ((selectedRecording (W := W) A n plan decode active).capture
      (V19PreKeyExecution.boundary A n i) t c memory).run ρ =
      if active i then ((single (W := W) A n plan decode i).write t (c,ρ)).map
        (fun out => some ([],Function.update memory i out.1,out.2.2))
      else PMF.pure (some ([],memory,ρ)) := by
  have here : scheduled A n (V19PreKeyExecution.boundary A n i + 1) = some i := scheduled_answer A n i
  change ((if (scheduled A n _).any active then _ else idle memory).run ρ) = _
  cases h : active i
  · simpa [here,h] using idle_run memory ρ
  · simpa [here,h] using capture_at A n plan decode i t c memory ρ

/-- On the capture tick the sender sees exactly the posterior of the
single-copy recorder. The measured list is carried only in private memory. -/
theorem emit_at (i : Fin (A.copies.count n)) (p : Row (recording (W := W) A n plan decode)) :
    emit (recording (W := W) A n plan decode) (V19PreKeyExecution.boundary A n i) p =
      ((single (W := W) A n plan decode i).write p.transcript (p.control,p.state)).bind (fun out =>
        ((C.send (V19PreKeyExecution.boundary A n i) p.transcript p.control).run out.2.2).map fun o =>
          o.map fun (m,c,s) => ⟨m,c,s,Function.update p.memory i out.1⟩) := by
  rw [emit_of_no_post _ rfl, emitBefore, capture_at, PMF.bind_map]
  rfl

end Schedule

section Hit

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (n : ℕ)
private abbrev S := V19Grid.schedule I.wire f

/-- Decode the key from the receiver reply to the first mask, which is
already visible by the time the sender emits the digest. -/
def visibleKey (i : Fin ((S I f).copies.count n)) (t : Transcript) : Option (Index.Keys F n) :=
  ((t[V19PreKeyExecution.boundary (S I f) n i]?).bind (fun p =>
    InteractiveHashing.decodeBits ((S I f).setup n).keyWidth p.2)).map fun key =>
      I.wire.read n ((Equiv.cast (congrArg Bits (V19Grid.keyWidth I.wire f n))) key)

/-- A digest match selects wire branch one (`false`). A miss selects wire
branch two (`true`). The receiver's fair reply is compared with this choice. -/
def choose (i : Fin ((S I f).copies.count n)) (t : Transcript) (digest : Message)
    (memory : Lists F (S I f) n W) : Bool :=
  !(visibleKey I f n i t).any (fun key =>
    decide (∃ l a, memory i l = some a ∧ F.targetHashGame.hash n key a = digest))

theorem choose_wire {i : Fin ((S I f).copies.count n)} {t : Transcript} {key : Index.Keys F n}
    (seen : visibleKey I f n i t = some key) (digest : Message) (memory : Lists F (S I f) n W) (b : Bool) :
    b = choose I f n i t digest memory ↔
      (b = false ∧ ∃ l a, memory i l = some a ∧ F.targetHashGame.hash n key a = digest) ∨
      (b = true ∧ ¬ ∃ l a, memory i l = some a ∧ F.targetHashGame.hash n key a = digest) := by
  unfold choose
  rw [seen]
  cases b <;> simp [Option.any]

/-- On an honest serialized key packet the private predicate tests exactly
the same digest event as the recorded collision reduction. -/
theorem choose_tape {i : Fin ((S I f).copies.count n)} {t : Transcript} {tape : Tape (S I f) n}
    {mask : Message} (keyPacket : t[V19PreKeyExecution.boundary (S I f) n i]? =
      some (mask,List.ofFn (layout (S I f) n i tape).1))
    (digest : Message) (memory : Lists F (S I f) n W) :
    choose I f n i t digest memory = false ↔ V19RecordedCollision.hit I f n i (memory i) tape digest := by
  simp [choose, visibleKey, keyPacket, V19RecordedCollision.hit, V19RecordedCollision.tapeKey, Option.any]

private theorem maskKey_packet {H : HonestOpening.Primitives} {a r : ℕ} (setup : CopySetup H a)
    {t : Transcript} {mask : Bits (a+1)} {raw : Bits setup.keyWidth}
    (parsed : setup.maskKey (r₁ := r) t = some (mask,raw)) :
    t[r]? = some (List.ofFn mask,List.ofFn raw) := by
  unfold CopySetup.maskKey at parsed
  cases dropped : t.drop r with
  | nil => simp [dropped] at parsed
  | cons first rest =>
    rcases first with ⟨m,k⟩
    rw [dropped] at parsed
    cases hm : InteractiveHashing.decodeBits (a+1) m with
    | none => simp [hm] at parsed
    | some m' =>
      cases hk : InteractiveHashing.decodeBits setup.keyWidth k with
      | none => simp [hm,hk] at parsed
      | some k' =>
        simp [hm,hk] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        rw [← Nat.add_zero r, ← List.getElem?_drop (xs := t) (i := r)]
        simp [dropped, CopySetup.decodeBits_word hm, CopySetup.decodeBits_word hk]

private theorem honestKeyPacket (R : PublicStop.Rule) (normal : (S I f).normal n = true)
    (i : Fin ((S I f).copies.count n)) {t : Transcript} {tape : Tape (S I f) n}
    (answered : V19SenderKey.Answered (R.protocol (S I f).copies.protocol) n tape t)
    {mask : Bits ((S I f).inputPred n+1)} {raw : Bits ((S I f).setup n).keyWidth}
    (parsed : ((S I f).setup n).maskKey (r₁ := (S I f).firstRounds n)
      (t.drop (i.val*(S I f).copies.span n)) = some (mask,raw)) :
    t[V19PreKeyExecution.boundary (S I f) n i]? = some (List.ofFn mask,List.ofFn (layout (S I f) n i tape).1) := by
  let off := i.val*(S I f).copies.span n
  let r := (S I f).firstRounds n
  have packet := maskKey_packet ((S I f).setup n) parsed
  change (t.drop off)[r]? = _ at packet
  rw [List.getElem?_drop] at packet
  obtain ⟨inside,elem⟩ := List.getElem?_eq_some_iff.mp packet
  have honest := answered (off+r) inside
  rw [elem,List.take_add] at honest
  let pre := t.take off
  let localWire := (t.drop off).take r
  have preLen : pre.length = off := by simp [pre,Nat.min_eq_left (show off ≤ t.length by omega)]
  have localLen : localWire.length = r := by
    simp [localWire,Nat.min_eq_left (show r ≤ t.length-off by omega)]
  let pair := layout (S I f) n i tape
  have replace : inject (S I f) n i pair.1 pair.2 = tape := (layout (S I f) n i).symm_apply_apply _
  have sent := at_key (S I f) n i R normal pair.1 pair.2 pre localWire preLen localLen (List.ofFn mask)
  rw [replace] at sent
  change List.ofFn raw = (R.protocol (S I f).copies.protocol).reply n tape (pre++localWire) (List.ofFn mask) at honest
  rw [sent] at honest
  have key : raw = pair.1 := by
    split at honest
    · exact List.ofFn_inj.mp honest
    · have empty := congrArg List.length honest
      simp only [List.length_ofFn,List.length_nil] at empty
      funext u
      have := u.isLt
      omega
  rw [key] at packet
  exact packet

/-- A genuine branch answer reads the earlier honest key and selects exactly
the matched first branch and unmatched second branch of the private recorder. -/
theorem choose_at_answer (R : PublicStop.Rule) (normal : (S I f).normal n = true)
    (i : Fin ((S I f).copies.count n)) {t : Transcript} {tape : Tape (S I f) n}
    (answered : V19SenderKey.Answered (R.protocol (S I f).copies.protocol) n tape t)
    (time : t.length = answerAt (S I f) n i) (digest : Message) (memory : Lists F (S I f) n W)
    (b : Bool) (reply : (R.protocol (S I f).copies.protocol).reply n tape t digest = [b]) :
    b = ((S I f).setup n).branch ((S I f).copies.receiverTape n tape i) ∧
    (b = choose I f n i t digest memory ↔
      (b = false ∧ V19RecordedCollision.hit I f n i (memory i) tape digest) ∨
      (b = true ∧ ¬ V19RecordedCollision.hit I f n i (memory i) tape digest)) := by
  let off := i.val*(S I f).copies.span n
  let r := (S I f).firstRounds n
  change t.length = off + r + 1 at time
  let pre := t.take off
  let localWire := t.drop off
  have split : pre ++ localWire = t := List.take_append_drop _ _
  have preLen : pre.length = off := by simp [pre,Nat.min_eq_left (show off ≤ t.length by omega)]
  have localLen : localWire.length = r+1 := by simp [localWire]; omega
  have sent := reply_at_answer (S I f) n i R normal tape pre localWire preLen localLen digest
  rw [split,reply] at sent
  split at sent
  · rename_i valid
    have first : b = ((S I f).setup n).branch ((S I f).copies.receiverTape n tape i) := by simpa using sent
    simp only [Bool.and_eq_true] at valid
    have maskLive : (((S I f).setup n).maskKey (r₁ := r) localWire).isSome :=
      valid.1.2
    obtain ⟨⟨mask,raw⟩,read⟩ := Option.isSome_iff_exists.mp maskLive
    have packet := honestKeyPacket I f n R normal i answered read
    have hit := choose_tape I f n packet digest memory
    refine ⟨first,?_⟩
    cases choice : choose I f n i t digest memory <;> cases b <;> simp_all
  · simp at sent

end Hit

end
end OwfCommit.V19ScheduledRecorder
