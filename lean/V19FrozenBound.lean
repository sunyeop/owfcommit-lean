import V19MarkedAggregate
import V19MarkedGapLink
import V19PendingSelection

/-! The compiler bound for the actual recorded execution at one public component. -/
namespace OwfCommit.V19FrozenBound

open NativeSenderOpening V19PrivateStopping V19PublicKey V19InstrumentReflection RecorderInstrument
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
variable {W : ℕ} [NeZero W] {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (component : Fin ((A I f).componentsPred n+1))
  (plan : Fin ((A I f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n))) (L : Implementation C) (negate : Bool)
  (positive : 1 ≤ n) (dummy : Bits (F.width n)) (normal : (A I f).normal n = true)

private abbrev active := componentActive (A I f) n component
private abbrev copies := V19MarkedDecomposition.componentCopies (A I f) n component
private abbrev s := (A I f).repetitionsPred n+1
private abbrev D := V19ScheduledRecorder.selectedRecording (W := W) (A I f) n plan decode (active I f n component)
private abbrev choose := V19ScheduledRecorder.choose (W := W) I f n

def stoppedGap : ℝ :=
  let test := V19MarkedDecomposition.frozenTest (D I f C n component plan decode (W := W)) (A I f) n R
    (choose I f n (W := W)) negate normal component
  (test false true).toReal - (test true true).toReal

def hitGap : ℝ := ∑ j : Fin (s I f n), V19MarkedAggregate.retained I f C R n plan decode
  (active I f n component) L negate positive (copies I f n component j) (W := W)

def fresh (j : Fin (s I f n)) : ℝ := V19MarkedAggregate.fresh I f C R n plan decode
  (active I f n component) L negate positive (copies I f n component j) (W := W)

/-- The binary selector draws the target before receiving the native key. -/
def collision : ℝ := (V19PendingSelection.experiment I f n component C R plan decode dummy negate L positive
  (W := W) true).toReal

include normal in
theorem hit_square :
    4*(hitGap I f C R n component plan decode L negate positive (W := W))^2 ≤
      (V19PendingSelection.padded (s I f n) : ℝ) * W *
        collision I f C R n component plan decode L negate positive dummy (W := W) +
        (∑ j, fresh I f C R n component plan decode L negate positive (W := W) j) / 2 := by
  have h := V19MarkedAggregate.sum_gap I f C R n plan decode (active I f n component) L negate positive dummy
    (copies I f n component) (W := W) normal (V19PendingSelection.copy_active I f n component)
  change 4*(hitGap I f C R n component plan decode L negate positive (W := W))^2 ≤
    (W : ℝ) * (∑ j : Fin (s I f n), (V19PendingCollision.experiment I f C R n
      (V19PendingSelection.copy I f n component j) negate L dummy positive plan decode (active I f n component)
      (W := W) true).toReal) + (∑ j, fresh I f C R n component plan decode L negate positive (W := W) j) / 2 at h
  rw [V19PendingSelection.experiment_sum I f n component C R plan decode dummy negate L positive] at h
  simpa only [collision,mul_left_comm,mul_assoc] using h

theorem tail :
    |stoppedGap I f C R n component plan decode negate normal (W := W) -
      hitGap I f C R n component plan decode L negate positive (W := W)| ≤ (1/2 : ℝ)^(s I f n)/2 := by
  let D := D I f C n component plan decode (W := W)
  let ch := choose I f n (W := W)
  let noHit := V19NoHitGap.componentTest D (A I f) n R ch negate normal component
  let read := fun (m : D.Memory) (k : Fin ((A I f).copies.count n)) => m k
  have decomp := V19MarkedDecomposition.frozen_gap D (A I f) n R ch negate normal component read
  have terms (j : Fin (s I f n)) : V19MarkedDecomposition.rawMarkedGap D (A I f) n R ch negate normal
      component read (copies I f n component j) =
      V19MarkedAggregate.retained I f C R n plan decode (active I f n component) L negate positive
        (copies I f n component j) (W := W) := by
    rw [V19MarkedGapLink.rawMarkedGap_eq_retained I f C R n component j D read L negate positive normal]
    simp only [V19MarkedMass.mean,V19MarkedAggregate.retained,V19PendingCollision.gap,V19MarkedSecond.average,
      mul_add,Finset.sum_add_distrib]
    rfl
  change stoppedGap I f C R n component plan decode negate normal (W := W) =
    ((noHit false true).toReal - (noHit true true).toReal) +
      ∑ j, V19MarkedDecomposition.rawMarkedGap D (A I f) n R ch negate normal component read
        (copies I f n component j) at decomp
  simp_rw [terms] at decomp
  rw [decomp,hitGap,add_sub_cancel_right]
  exact V19NoHitGap.component_gap D (A I f) n R ch negate normal component

/-- The signed gap of the recorded native test, including every abort and
every first-hit repetition. The forced success probabilities are physical
word readouts under the original conditional posteriors. -/
theorem stopped_bound :
    |stoppedGap I f C R n component plan decode negate normal (W := W)| ≤
      (1/2 : ℝ)^(s I f n)/2 + Real.sqrt ((V19PendingSelection.padded (s I f n) : ℝ) * W *
        collision I f C R n component plan decode L negate positive dummy (W := W) +
        (∑ j, fresh I f C R n component plan decode L negate positive (W := W) j) / 2) / 2 := by
  let g := stoppedGap I f C R n component plan decode negate normal (W := W)
  let h := hitGap I f C R n component plan decode L negate positive (W := W)
  let c := (V19PendingSelection.padded (s I f n) : ℝ) * W *
    collision I f C R n component plan decode L negate positive dummy (W := W) +
    (∑ j, fresh I f C R n component plan decode L negate positive (W := W) j) / 2
  have square : (2*|h|)^2 ≤ c := by
    rw [mul_pow,sq_abs]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      hit_square I f C R n component plan decode L negate positive dummy normal (W := W)
  have root := Real.le_sqrt_of_sq_le square
  have rem : |g-h| ≤ (1/2 : ℝ)^(s I f n)/2 := tail I f C R n component plan decode L negate positive normal
  have triangle : |g| ≤ |g-h| + |h| := by simpa using abs_add_le (g-h) h
  change |g| ≤ _ + Real.sqrt c / 2
  linarith

end
end OwfCommit.V19FrozenBound
