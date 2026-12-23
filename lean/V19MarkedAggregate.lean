import V19RecordingAggregate

/-! Aggregating signed gaps over the mutually exclusive first-hit repetitions. -/
namespace OwfCommit.V19MarkedAggregate
open NativeSenderOpening V19PrivateStopping V19PublicKey V19RecordedRun V19InstrumentReflection
open RecorderInstrument V19SenderUnlisted
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
variable {W : ℕ} [NeZero W] {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((A I f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n))) (active : Active (A I f) n)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))
private abbrev D := V19ScheduledRecorder.selectedRecording (W := W) (A I f) n plan decode active
private abbrev choose := V19ScheduledRecorder.choose (W := W) I f n
variable (i : Fin ((A I f).copies.count n))
private abbrev μ := V19PendingCollision.markedLaw (W := W) I f C R n i plan decode active
private abbrev e := V19PendingCollision.markedIndex (W := W) I f C R n i plan decode active
private abbrev one := V19PendingCollision.gap I f C R n i (μ I f C R n plan decode active i (W := W))
  (e I f C R n plan decode active i (W := W)) negate
private abbrev secondMean := V19MarkedSecond.average I f C R n (D I f C n plan decode active (W := W))
  (choose I f n (W := W)) active (fun saved k => saved k) i L negate positive

def retained : ℝ := one I f C R n plan decode active negate i (W := W) +
  secondMean I f C R n plan decode active L negate positive i (W := W) Measurement.gap

def collision : ℝ :=
  (V19PendingCollision.experiment I f C R n i negate L dummy positive plan decode active (W := W) true).toReal

def fresh : ℝ := (((V19MarkedSecond.fresh I f C R n (D I f C n plan decode active (W := W))
  (choose I f n (W := W)) active (fun saved k => saved k) i L negate positive).map Option.isSome) true).toReal

variable {J : Type} [Fintype J] (copies : J ↪ Fin ((A I f).copies.count n))

/-- All gaps retain their original probability mass. The number of repetitions
does not multiply the sum of verification probabilities. -/
theorem sum_gap (normal : (A I f).normal n = true) (eligible : ∀ j, active (copies j) = true) :
    4 * (∑ j, retained I f C R n plan decode active L negate positive (copies j) (W := W))^2 ≤
      (W : ℝ) * (∑ j, collision I f C R n plan decode active L negate positive dummy (copies j) (W := W)) +
        (∑ j, fresh I f C R n plan decode active L negate positive (copies j) (W := W)) / 2 := by
  have h := V19RecordingAggregate.sum_gap I f C R n (D I f C n plan decode active (W := W))
    (choose I f n (W := W)) active (fun saved k => saved k) L negate positive dummy copies
  unfold collision
  simp_rw [V19PendingCollision.experiment_eq_physical I f C R n _ negate L dummy positive plan decode active normal (eligible _)]
  exact h

end
end OwfCommit.V19MarkedAggregate
