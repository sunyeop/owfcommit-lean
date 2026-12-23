import V19OrderedArrival
import V19PendingCollision

/-! In the native two-stage collision experiment, the announced target is
read from a uniform slot of the actual recorded mask emission. The key is
then used to answer that very emission. -/
namespace OwfCommit.V19OrderedCollision

open V19KeyInjection V19PublicKey V19RecordedRun NativeSenderOpening CompilerTarget
open V19PrivateStopping V19OrderedArrival
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
variable (i : Fin ((S I f).copies.count n)) {W : ℕ} [NeZero W]
  (choose : Predicate D (S I f) n) (active : Active (S I f) n)
  (slots : D.Memory → Fin ((S I f).copies.count n) → Slots F n W)

private abbrev cut := V19PreKeyExecution.boundary (S I f) n i

private def entry (saved : Option (Saved D)) (l : Fin W) : Option (Bits (F.width n)) :=
  saved.bind fun m => slots m.emission.memory i l

abbrev Memory (W : ℕ) := Rest (S I f) n i × Option (Saved D) × Fin W

abbrev Packet (W : ℕ) := Bits (F.width n) × Memory I f D n i W

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (dummy : Bits (F.width n)) (positive : 1 ≤ n)

private def save (z : Rest (S I f) n i) (p : Option (Row D)) : PMF (Packet I f D n i W) :=
  (emission D (cut I f n i) p).bind fun saved =>
    (PMF.uniformOfFintype (Fin W)).map fun l =>
      ((entry I f D n i slots saved l).getD dummy,z,saved,l)

/-- Record the actual emitted mask and announce a uniform list slot before
receiving the native challenge key. An absent slot announces the dummy. -/
def first : PMF (Packet I f D n i W) :=
  (PMF.uniformOfFintype (Rest (S I f) n i)).bind fun z =>
    (V19PendingPrefix.pendingBefore D (S I f) n R choose i z active).bind
      (save I f D n i slots dummy z)

private abbrev readSelection (tape : Tape (S I f) n) :=
  V19MarkedDraw.readSelected D (S I f) n R slots i tape

private def respond (a : Bits (F.width n)) (saved : Option (Saved D)) (l : Fin W)
    (tape : Tape (S I f) n) : PMF (Option (Bits (F.width n))) :=
  (kernel D (S I f) n R choose active tape i saved).bind fun seen =>
    V19RecordedCollision.candidate I f C R n i L negate positive a
      (entry I f D n i slots saved l) tape (readSelection I f D R n i slots tape seen).2.2

/-- Insert the challenge as the real key reply to the saved mask and pass
the selected mark and the physical terminal state to the collision test. -/
def second (key : Index.Keys F n) (a : Bits (F.width n)) (m : Memory I f D n i W) :
    PMF (Option (Bits (F.width n))) :=
  respond I f D R n i choose active slots L negate positive a m.2.1 m.2.2
    (inject (S I f) n i (V19KeyInjection.send I f n key) m.1)

def experiment : PMF Bool :=
  (first I f D R n i choose active slots dummy).bind fun am =>
    (Index.keys F n).bind fun key =>
      (second I f D R n i choose active slots L negate positive key am.1 am.2).map
        (accepts (F.shiftedHash n key) am.1)

private def scoreSaved (am : Packet I f D n i W) (tape : Tape (S I f) n) : PMF Bool :=
  (respond I f D R n i choose active slots L negate positive am.1 am.2.2.1 am.2.2.2 tape).map
    (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape)) am.1)

/-- The key is independent of the saved emission and selected slot. Keep
the actual public packet and posterior while replaying the full tape law. -/
theorem replay (normal : (S I f).normal n = true) :
    experiment I f D R n i choose active slots L negate dummy positive =
      (PMF.uniformOfFintype (Tape (S I f) n)).bind fun tape =>
        ((pruned D (S I f) n R choose tape active).run (cut I f n i)).bind fun p =>
          (save I f D n i slots dummy (layout (S I f) n i tape).2 p).bind
            (fun am => scoreSaved I f D R n i choose active slots L negate positive am tape) := by
  have native := V19PendingPrefix.replay_native D n R I f normal i choose active
    (save I f D n i slots dummy) (scoreSaved I f D R n i choose active slots L negate positive)
  rw [native]
  unfold experiment first
  simp only [PMF.bind_bind,second,scoreSaved,V19RecordedCollision.tapeKey_inject,save,PMF.bind_map,
    Function.comp_def]

private abbrev score := V19RecordedCollision.slotTrial I f C R n i (W := W) L negate dummy positive

omit [NeZero W] in
private theorem scoreSaved_eq (persist : DigestSlots D (S I f) n i slots)
    (z : Rest (S I f) n i) (saved : Option (Saved D)) (l : Fin W) (tape : Tape (S I f) n) :
    scoreSaved I f D R n i choose active slots L negate positive
      ((entry I f D n i slots saved l).getD dummy,z,saved,l) tape =
      (kernel D (S I f) n R choose active tape i saved).bind fun seen =>
        score I f (C := C) R n i L negate dummy positive (readSelection I f D R n i slots tape seen) l := by
  unfold scoreSaved respond
  rw [PMF.map_bind,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  congr 1
  funext seen supported
  cases seen with
  | none =>
    change (PMF.pure (none : Option (Bits (F.width n)))).map
      (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape))
        ((entry I f D n i slots saved l).getD dummy)) =
      (PMF.pure (none : Option (Bits (F.width n)))).map
        (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape)) dummy)
    simp [PMF.pure_map,accepts]
  | some seen =>
    obtain ⟨h,t⟩ := seen
    cases saved with
    | none => simp at supported
    | some saved =>
      have same := kernel_slots D (S I f) n R choose active tape i slots persist
        (saved := saved) (h := h) (terminal := t) supported
      have single := congrFun same l
      change _ = (((V19RecordedCollision.candidate I f C R n i L negate positive
        ((slots h.emission.memory i l).getD dummy) (slots h.emission.memory i l) tape t).map
          (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape))
            ((slots h.emission.memory i l).getD dummy))))
      rw [single]
      rfl

abbrev markedLaw := V19MarkedDraw.fair D (S I f) n R choose active slots i

abbrev markedIndex := V19MarkedDraw.index D (S I f) n R choose active slots i

/-- The native experiment has the same law as reading a uniform slot on
the physical marked terminal rows. Their original weights include aborts. -/
theorem experiment_eq_physical (normal : (S I f).normal n = true)
    (persist : DigestSlots D (S I f) n i slots) :
    experiment I f D R n i choose active slots L negate dummy positive =
      V19PendingCollision.physical I f C R n i (markedLaw I f D R n i choose active slots)
        negate L dummy positive := by
  rw [replay I f D R n i choose active slots L negate dummy positive normal,V19PendingCollision.physical]
  unfold markedLaw
  rw [fair_draw D (S I f) n R choose active i slots normal]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,save]
  congr 1
  funext tape
  congr 1
  funext p
  congr 1
  funext saved
  simp_rw [scoreSaved_eq I f D R n i choose active slots L negate dummy positive persist]
  exact PMF.bind_comm _ _ _

/-- The ordered first-hit collision bound pays one factor for the number
of slots in a recorded list. -/
theorem ordered_collision (normal : (S I f).normal n = true)
    (persist : DigestSlots D (S I f) n i slots) :
    4 * (V19PendingCollision.gap I f C R n i (markedLaw I f D R n i choose active slots)
      (markedIndex I f D R n i choose active slots) negate)^2 ≤
      V19PendingCollision.verifiedMass I f C R n i (markedLaw I f D R n i choose active slots)
        (markedIndex I f D R n i choose active slots) negate * (W : ℝ) *
          (experiment I f D R n i choose active slots L negate dummy positive true).toReal := by
  rw [experiment_eq_physical I f D R n i choose active slots L negate dummy positive normal persist]
  exact V19PendingCollision.weighted_collision I f C R n i _ _ negate L dummy positive (fun _ _ _ h =>
    V19MarkedDraw.fair_answered D (S I f) n R choose active slots i h)

end
end OwfCommit.V19OrderedCollision
