import V19RecordedCollision
import V19PendingPrefix
import V19PendingArrival
import V19MarkedDraw

/-! Physical branch-one collisions from the pending first-hit reduction. -/
namespace OwfCommit.V19PendingCollision

open V19KeyInjection V19PublicKey V19RecordedRun NativeSenderOpening CompilerTarget
open scoped Classical ENNReal ComplexOrder
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev Terminal := V19SenderCollision.Terminal (S I f) R C n
variable (i : Fin ((S I f).copies.count n)) {W : ℕ}

abbrev Draw (W : ℕ) := Slots F n W × Tape (S I f) n × Option (Terminal I f C R n)

private abbrev sector := V19RecordedCollision.sector I f C R n i (W := W)

variable {k : ℕ} (μ : PMF (Draw I f C R n W)) (e : Fin k ≃ μ.support) (negate : Bool)

def gap : ℝ :=
  ∑ j, ProverResponseLaw.prefixWeight μ e j * (sector I f C R n i negate (e j).val).1

def verifiedMass : ℝ :=
  ∑ j, ProverResponseLaw.prefixWeight μ e j * (sector I f C R n i negate (e j).val).2

variable (L : V19InstrumentReflection.Implementation C) (dummy : Bits (F.width n)) (positive : 1 ≤ n)

private abbrev score := V19RecordedCollision.slotTrial I f C R n i (W := W) L negate dummy positive

private def slotSum (row : Draw I f C R n W) : ℝ :=
  ∑ l, (score I f C R n i negate L dummy positive row l true).toReal

private theorem row_square (row : Draw I f C R n W)
    (honest : ∀ p, row.2.2 = some p → p.tape = row.2.1 ∧
      V19SenderKey.Answered (P I f R) n row.2.1 p.transcript) :
    4 * (sector I f C R n i negate row).1 ^ 2 ≤
      (sector I f C R n i negate row).2 * slotSum I f C R n i negate L dummy positive row := by
  rcases row with ⟨list,tape,_ | p⟩
  · simp [sector,V19RecordedCollision.sector]
  cases parsed : V19SenderCollision.parse (S I f) R C n i p with
  | none => simp [sector,V19RecordedCollision.sector,parsed]
  | some D =>
    by_cases matched : V19RecordedCollision.hit I f n i list tape D.head.hash
    · have hasHit := matched
      obtain ⟨l,a,entry,hits⟩ := hasHit
      obtain ⟨same,replies⟩ := honest p rfl
      have header := D.header
      rw [V19SenderCollision.parse_transcript (S I f) R C n i p parsed] at header
      have hk := V19SenderKey.header_key_of_replies C (S I f) n i R D.normal (same.symm ▸ replies) header
      have keyEq : D.decodedKey = V19RecordedCollision.tapeKey I f n i tape := by
        unfold V19RecordedCollision.tapeKey
        rw [layout_read]
        change I.wire.read n ((Equiv.cast (congrArg Bits (V19Grid.keyWidth I.wire f n))) D.head.key) = _
        rw [hk,same]
      have matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash := keyEq ▸ hits
      let dilation := V19InstrumentReflection.ofUnitary C (P I f R) n p negate
        (L.implement p.transcript p.control) (L.initialized p.transcript p.control)
      have h := V19PhysicalReadout.squared_gap_le_measured_collision D dilation.gates negate positive a
        dilation.compression matching
      have atSlot : V19PhysicalReadout.measuredCollision D dilation.gates positive a =
          (score I f C R n i negate L dummy positive (list,tape,some p) l true).toReal := by
        change V19PhysicalReadout.measuredCollision D dilation.gates positive a =
          (((V19RecordedCollision.candidate I f C R n i L negate positive ((list l).getD dummy) (list l)
            tape (some p)).map (accepts (F.targetHashGame.hash n (V19RecordedCollision.tapeKey I f n i tape))
              ((list l).getD dummy))) true).toReal
        simp [V19RecordedCollision.candidate,parsed,entry,hits,V19PhysicalReadout.measuredCollision,dilation,keyEq]
      have nn : 0 ≤ V19RecordedCollision.rowVerified I f R n (localTest C (P I f R) n p) :=
        (Complex.nonneg_iff.mp (OpeningHybrid.verified_pos _ (P I f R) n).trace_nonneg).1
      simp only [sector,V19RecordedCollision.sector,parsed,matched,ite_true]
      change _ ≤ V19RecordedCollision.rowVerified I f R n (localTest C (P I f R) n p) * _
      refine h.trans (mul_le_mul_of_nonneg_left ?_ nn)
      rw [atSlot,slotSum]
      exact Finset.single_le_sum (f := fun j => (score I f C R n i negate L dummy positive
        (list,tape,some p) j true).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ l)
    · simp [sector,V19RecordedCollision.sector,parsed,matched]

variable [NeZero W]

/-- Draw a uniform slot of the saved list on the unchanged terminal PMF. -/
def physical : PMF Bool := μ.bind fun row =>
  (PMF.uniformOfFintype (Fin W)).bind (score I f C R n i negate L dummy positive row)

private theorem uniform_true (trial : Fin W → PMF Bool) :
    (((PMF.uniformOfFintype (Fin W)).bind trial) true).toReal =
      (∑ l, (trial l true).toReal) / (W : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum,div_eq_inv_mul]
  · exact fun l _ => ENNReal.mul_ne_top ((PMF.uniformOfFintype (Fin W)).apply_ne_top _) ((trial l).apply_ne_top _)

private theorem physical_true :
    (W : ℝ) * (physical I f C R n i μ negate L dummy positive true).toReal =
      ∑ j, ProverResponseLaw.prefixWeight μ e j * slotSum I f C R n i negate L dummy positive (e j).val := by
  unfold physical
  rw [ProverResponseLaw.Sectors.bind_support μ e,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,uniform_true,slotSum,ProverResponseLaw.prefixWeight,
      ← mul_div_assoc,← Finset.sum_div]
    rw [mul_div_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne W))]
  · exact fun j _ => ENNReal.mul_ne_top (μ.apply_ne_top _)
      (((PMF.uniformOfFintype (Fin W)).bind _).apply_ne_top _)

/-- The squared signed gap on digest-hit first-branch rows pays only one
factor of the number of pre-key slots. Abort rows retain their original weight. -/
theorem weighted_collision
    (honest : ∀ (list : Slots F n W) (tape : Tape (S I f) n) (p : Terminal I f C R n),
      (list,tape,some p) ∈ μ.support → p.tape = tape ∧
        V19SenderKey.Answered (P I f R) n tape p.transcript) :
    4 * (gap I f C R n i μ e negate)^2 ≤
      verifiedMass I f C R n i μ e negate * (W : ℝ) * (physical I f C R n i μ negate L dummy positive true).toReal := by
  rw [mul_assoc,physical_true I f C R n i μ e negate L dummy positive]
  apply V19SenderCollision.weighted_square _ _ _ _ (fun _ => ENNReal.toReal_nonneg)
    (fun j => V19RecordedCollision.sector_nonneg I f C R n i negate (e j).val)
    (fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  intro j
  apply row_square I f C R n i negate L dummy positive
  intro p eq
  have supported := (e j).property
  generalize (e j).val = row at eq supported ⊢
  obtain ⟨list,tape,endState⟩ := row
  change endState = some p at eq
  subst endState
  exact honest list tape p supported

section Stages

open RecorderInstrument V19PrivateStopping

variable {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((S I f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n))) (active : Active (S I f) n)

private abbrev recorder := V19ScheduledRecorder.selectedRecording (W := W) (S I f) n plan decode active
private abbrev Saved := V19PendingArrival.Saved (W := W) (S I f) n plan decode active
private abbrev choose := V19ScheduledRecorder.choose (W := W) I f n
private abbrev cut := V19PreKeyExecution.boundary (S I f) n i

private def entry (saved : Option (Saved I f C n plan decode active (W := W))) (l : Fin W) :
    Option (Bits (F.width n)) := saved.bind fun p => p.memory i l

abbrev Memory := Rest (S I f) n i × Option (Saved I f C n plan decode active (W := W)) × Fin W

abbrev Packet := Bits (F.width n) × Memory I f C n i plan decode active (W := W)

private def save (z : Rest (S I f) n i) (p : Option (Saved I f C n plan decode active (W := W))) :
    PMF (Packet I f C n i plan decode active (W := W)) :=
  (V19PendingArrival.capture (W := W) (S I f) n plan decode active i p).bind fun saved =>
    (PMF.uniformOfFintype (Fin W)).map fun l =>
      ((entry I f C n i plan decode active saved l).getD dummy,z,saved,l)

/-- Capture from the actual pending prefix and announce a uniform list slot
before the native challenge key. An aborted prefix announces the dummy. -/
def first : PMF (Packet I f C n i plan decode active (W := W)) :=
  (PMF.uniformOfFintype (Rest (S I f) n i)).bind fun z =>
    (V19PendingPrefix.pendingBefore (recorder I f C n plan decode active (W := W))
      (S I f) n R (choose I f n (W := W)) i z active).bind
        (save I f C n i dummy plan decode active z)

private abbrev kernel (tape : Tape (S I f) n) :=
  V19PendingArrival.kernel (W := W) (S I f) n plan decode active R (choose I f n (W := W)) tape i

private abbrev readSelection (tape : Tape (S I f) n) :=
  V19MarkedDraw.readSelected (recorder I f C n plan decode active (W := W)) (S I f) n R
    (fun saved k => saved k) i tape

private def respond (a : Bits (F.width n)) (saved : Option (Saved I f C n plan decode active (W := W)))
    (l : Fin W) (tape : Tape (S I f) n) : PMF (Option (Bits (F.width n))) :=
  (kernel I f C R n i plan decode active tape saved).bind fun seen =>
    V19RecordedCollision.candidate I f C R n i L negate positive a
      (entry I f C n i plan decode active saved l) tape
      (readSelection I f C R n i plan decode active tape seen).2.2

/-- Send the challenge on the selected key wire and continue the saved
sender through the real first-hit filter and physical reflection. -/
def second (key : Index.Keys F n) (a : Bits (F.width n))
    (m : Memory I f C n i plan decode active (W := W)) : PMF (Option (Bits (F.width n))) :=
  respond I f C R n i negate L positive plan decode active a m.2.1 m.2.2
    (inject (S I f) n i (V19KeyInjection.send I f n key) m.1)

def experiment : PMF Bool :=
  (first I f C R n i dummy plan decode active (W := W)).bind fun am =>
    (Index.keys F n).bind fun key =>
      (second I f C R n i negate L positive plan decode active key am.1 am.2).map
        (accepts (F.shiftedHash n key) am.1)

private def scoreSaved (am : Packet I f C n i plan decode active (W := W)) (tape : Tape (S I f) n) : PMF Bool :=
  (respond I f C R n i negate L positive plan decode active am.1 am.2.2.1 am.2.2.2 tape).map
    (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape)) am.1)

/-- Reinsert the native key without changing the distribution of the actual
pending prefix, list, measured posterior, or untouched receiver coins. -/
theorem replay (normal : (S I f).normal n = true) :
    experiment I f C R n i negate L dummy positive plan decode active (W := W) =
      (PMF.uniformOfFintype (Tape (S I f) n)).bind fun tape =>
        ((pruned (recorder I f C n plan decode active (W := W)) (S I f) n R (choose I f n (W := W)) tape active).run
          (cut I f n i)).bind fun p =>
            (save I f C n i dummy plan decode active (layout (S I f) n i tape).2 p).bind
              (fun am => scoreSaved I f C R n i negate L positive plan decode active am tape) := by
  have native := V19PendingPrefix.replay_native (recorder I f C n plan decode active (W := W)) n R I f normal i
    (choose I f n (W := W)) active (save I f C n i dummy plan decode active)
    (scoreSaved I f C R n i negate L positive plan decode active)
  rw [native]
  unfold experiment first
  simp only [PMF.bind_bind,second,scoreSaved,V19RecordedCollision.tapeKey_inject,save,PMF.bind_map,Function.comp_def]

private theorem scoreSaved_eq (z : Rest (S I f) n i) (saved : Option (Saved I f C n plan decode active (W := W)))
    (l : Fin W) (tape : Tape (S I f) n) :
    scoreSaved I f C R n i negate L positive plan decode active
      ((entry I f C n i plan decode active saved l).getD dummy,z,saved,l) tape =
      (kernel I f C R n i plan decode active tape saved).bind fun seen =>
        score I f C R n i negate L dummy positive (readSelection I f C R n i plan decode active tape seen) l := by
  unfold scoreSaved respond
  rw [PMF.map_bind,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  congr 1
  funext seen supported
  cases seen with
  | none =>
    change (PMF.pure (none : Option (Bits (F.width n)))).map
      (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape))
        ((entry I f C n i plan decode active saved l).getD dummy)) =
      (PMF.pure (none : Option (Bits (F.width n)))).map
        (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape)) dummy)
    simp [PMF.pure_map,accepts]
  | some seen =>
    obtain ⟨h,t⟩ := seen
    cases saved with
    | none =>
      change some (h,t) ∈ (V19PendingArrival.kernel (W := W) (S I f) n plan decode active R
        (choose I f n (W := W)) tape i none).support at supported
      simp at supported
    | some saved =>
      have same := V19PendingArrival.kernel_slots (S I f) n plan decode active R (choose I f n (W := W)) tape i
        (saved := saved) (h := h) (terminal := t) supported
      have single := congrFun same l
      change _ = (((V19RecordedCollision.candidate I f C R n i L negate positive
        ((h.emission.memory i l).getD dummy) (h.emission.memory i l) tape t).map
          (accepts (F.shiftedHash n (V19RecordedCollision.tapeKey I f n i tape))
            ((h.emission.memory i l).getD dummy))))
      rw [single]
      rfl

abbrev markedLaw := V19MarkedDraw.fair (recorder I f C n plan decode active (W := W)) (S I f) n R
  (choose I f n (W := W)) active (fun saved k => saved k) i

abbrev markedIndex := V19MarkedDraw.index (recorder I f C n plan decode active (W := W)) (S I f) n R
  (choose I f n (W := W)) active (fun saved k => saved k) i

/-- Choosing the slot before the challenge and reading it after the physical
first-hit continuation gives the same trial law on the marked terminal rows. -/
theorem experiment_eq_physical (normal : (S I f).normal n = true) (eligible : active i = true) :
    experiment I f C R n i negate L dummy positive plan decode active (W := W) =
      physical I f C R n i (markedLaw I f C R n i plan decode active (W := W)) negate L dummy positive := by
  rw [replay I f C R n i negate L dummy positive plan decode active normal,physical]
  unfold markedLaw
  rw [V19PendingArrival.fair_draw (S I f) n plan decode active R (choose I f n (W := W)) i normal eligible]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,save]
  congr 1
  funext tape
  congr 1
  funext p
  congr 1
  funext saved
  simp_rw [scoreSaved_eq I f C R n i negate L dummy positive plan decode active]
  exact PMF.bind_comm _ _ _

/-- A genuine pending first-hit copy has the native TCR reduction with the
original prefix and terminal weights, using one list-length factor. -/
theorem pending_collision (normal : (S I f).normal n = true) (eligible : active i = true) :
    4 * (gap I f C R n i (markedLaw I f C R n i plan decode active (W := W))
      (markedIndex I f C R n i plan decode active (W := W)) negate)^2 ≤
      verifiedMass I f C R n i (markedLaw I f C R n i plan decode active (W := W))
        (markedIndex I f C R n i plan decode active (W := W)) negate * (W : ℝ) *
          (experiment I f C R n i negate L dummy positive plan decode active (W := W) true).toReal := by
  rw [experiment_eq_physical I f C R n i negate L dummy positive plan decode active normal eligible]
  exact weighted_collision I f C R n i _ _ negate L dummy positive (fun _ _ _ h =>
    V19MarkedDraw.fair_answered (recorder I f C n plan decode active (W := W)) (S I f) n R
      (choose I f n (W := W)) active (fun saved k => saved k) i h)

end Stages
end
end OwfCommit.V19PendingCollision
