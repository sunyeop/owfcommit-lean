import OwfCommit.Recording.Coverage.RecordingAggregate
import OwfCommit.Binding.Ordered.OrderedCollision
import OwfCommit.Recording.Coverage.MarkedGapLink


/-! The compiler bound for the actual recorded execution at one public component. -/
namespace OwfCommit.OrderedBound

open NativeSenderOpening PrivateStopping PublicHashKey InstrumentReflection RecorderInstrument
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
variable {W : ℕ} [NeZero W] (component : Fin ((A I f).componentsPred n+1))
  (D : Recording C) (slots : D.Memory → PreKeyRecorder.Lists F (A I f) n W)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))
  (normal : (A I f).normal n = true)

private abbrev active := componentActive (A I f) n component
private abbrev copies := MarkedDecomposition.componentCopies (A I f) n component
private abbrev s := (A I f).repetitionsPred n+1
private abbrev choose := fun i t m x => PreKeyRecorder.choose I f n i t m (slots x)

def stoppedGap : ℝ :=
  let test := MarkedDecomposition.frozenTest D (A I f) n R (choose I f C n D slots) negate normal component
  (test false true).toReal - (test true true).toReal

private abbrev retained := RecordingAggregate.retained I f C R n D (choose I f C n D slots)
  (active I f n component) slots L negate positive

def hitGap : ℝ := ∑ j : Fin (s I f n), retained I f C R n component D slots L negate positive (copies I f n component j)

abbrev fresh := RecordingAggregate.fresh I f C R n D (choose I f C n D slots) (active I f n component) slots L negate positive

/-- Run the native target collision experiment on the selected repetition,
after the mask has been sent and before its key has been sampled. -/
abbrev trial (j : Fin (s I f n)) := OrderedCollision.experiment I f D R n (copies I f n component j)
  (choose I f C n D slots) (active I f n component) slots L negate dummy positive

variable (persist : ∀ j : Fin (s I f n),
  OrderedArrival.DigestSlots D (A I f) n (copies I f n component j) slots)

include normal persist in
theorem hit_square :
    4*(hitGap I f C R n component D slots L negate positive)^2 ≤
      (W : ℝ) * (∑ j, (trial I f C R n component D slots L negate positive dummy j true).toReal) +
      (∑ j, fresh I f C R n component D slots L negate positive (copies I f n component j)) / 2 := by
  have h := RecordingAggregate.sum_gap I f C R n D (choose I f C n D slots) (active I f n component)
    slots L negate positive dummy (copies I f n component)
  have eq (j : Fin (s I f n)) : (trial I f C R n component D slots L negate positive dummy j true).toReal =
      RecordingAggregate.collision I f C R n D (choose I f C n D slots) (active I f n component)
        slots L negate positive dummy (copies I f n component j) := by
    unfold trial RecordingAggregate.collision
    rw [OrderedCollision.experiment_eq_physical I f D R n _ _ _ _ L negate dummy positive normal (persist j)]
  simpa only [hitGap,retained,eq,fresh] using h

theorem tail :
    |stoppedGap I f C R n component D slots negate normal -
      hitGap I f C R n component D slots L negate positive| ≤ (1/2 : ℝ)^(s I f n)/2 := by
  let ch := choose I f C n D slots
  let noHit := NoHitGap.componentTest D (A I f) n R ch negate normal component
  let read := slots
  have decomp := MarkedDecomposition.frozen_gap D (A I f) n R ch negate normal component read
  have terms (j : Fin (s I f n)) : MarkedDecomposition.rawMarkedGap D (A I f) n R ch negate normal
      component read (copies I f n component j) =
      retained I f C R n component D slots L negate positive
        (copies I f n component j) := by
    rw [MarkedGapLink.rawMarkedGap_eq_retained I f C R n component j D read L negate positive normal]
    simp only [MarkedMass.mean,retained,RecordingAggregate.retained,PendingCollision.gap,MarkedSecond.average,
      mul_add,Finset.sum_add_distrib]
    rfl
  change stoppedGap I f C R n component D slots negate normal =
    ((noHit false true).toReal - (noHit true true).toReal) +
      ∑ j, MarkedDecomposition.rawMarkedGap D (A I f) n R ch negate normal component read
        (copies I f n component j) at decomp
  simp_rw [terms] at decomp
  rw [decomp,hitGap,add_sub_cancel_right]
  exact NoHitGap.component_gap D (A I f) n R ch negate normal component

include persist in
/-- The signed gap of the recorded native test, including every abort and
every first-hit repetition. The forced success probabilities are physical
word readouts under the original conditional posteriors. -/
theorem stopped_bound :
    |stoppedGap I f C R n component D slots negate normal| ≤
      (1/2 : ℝ)^(s I f n)/2 + Real.sqrt ((W : ℝ) * (∑ j, (trial I f C R n component D slots L negate positive dummy j true).toReal) +
        (∑ j, fresh I f C R n component D slots L negate positive (copies I f n component j)) / 2) / 2 := by
  let g := stoppedGap I f C R n component D slots negate normal
  let h := hitGap I f C R n component D slots L negate positive
  let c := (W : ℝ) * (∑ j, (trial I f C R n component D slots L negate positive dummy j true).toReal) +
    (∑ j, fresh I f C R n component D slots L negate positive (copies I f n component j)) / 2
  have square : (2*|h|)^2 ≤ c := by
    rw [mul_pow,sq_abs]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      hit_square I f C R n component D slots L negate positive dummy normal persist
  have root := Real.le_sqrt_of_sq_le square
  have rem : |g-h| ≤ (1/2 : ℝ)^(s I f n)/2 := tail I f C R n component D slots L negate positive normal
  have triangle : |g| ≤ |g-h| + |h| := by simpa using abs_add_le (g-h) h
  change |g| ≤ _ + Real.sqrt c / 2
  linarith

end
end OwfCommit.OrderedBound
