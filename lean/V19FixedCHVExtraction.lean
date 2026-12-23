import V19FixedCHVFamily
import V19FixedCHVBudget
import V19MeasuredExtraction

/-! Pool the actual fixed-accuracy CHV endpoint readouts and install the
certificate used by the public binding theorem. -/
namespace OwfCommit.V19FixedCHVExtraction

open V19PublicKey V19FixedCHVFamily
open V19HeavyPooledCHV (denominator denominator_pos fingerprintLoss)
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C)

private abbrev grid (I : Index F) (f : FunctionFamily d) := V19Grid.schedule I.wire f
private abbrev Component (n : ℕ) := Fin ((grid I f).componentsPred n + 1)
private abbrev Repetition (n : ℕ) := Fin ((grid I f).repetitionsPred n + 1)

/-- Per-copy guarantee after paying the fingerprint error. -/
def gain (n : ℕ) : ℝ :=
  (inversePower n a / 2)^2 / denominator (d := d) n (C n) - fingerprintLoss (S.width n)

private def branch (c j : ℕ) : InverterLaw d := fun n =>
  if hc : c < (grid I f).componentsPred n+1 then
    if hj : j < (grid I f).repetitionsPred n+1 then S.read n ⟨c,hc⟩ ⟨j,hj⟩
    else fun _ => PMF.pure none
  else fun _ => PMF.pure none

private theorem branch_at (n : ℕ) (c : Component (I := I) (f := f) n)
    (j : Repetition (I := I) (f := f) n) : branch S c.val j.val n = S.read n c j := by
  unfold branch
  rw [dite_eq_left c.isLt,dite_eq_left j.isLt]

variable (n : ℕ) (h : (grid I f).normal n = true)
local notation "p" => (S.input n h).native.recorder.pair
local notation "ε" => (inversePower n a / 2)
local notation "τ" => (V19HeavyPooledBudget.threshold I f n k)
local notation "rep" => (V19OrderedPublic.repetitionCount I f n : ℝ)

private theorem copy_lower (c : Component (I := I) (f := f) n)
    (j : Repetition (I := I) (f := f) n) (good : ε < p c j) :
    gain S n ≤ (V19HeavyPooledInversion.experiment (f n) (S.read n c j) true).toReal := by
  let P := S.endpoint n h c j
  have positive : 0 < ε := by unfold inversePower; positivity
  have runAt : branch S c.val j.val n = P.read := by
    rw [branch_at,Family.read,dite_eq_left h]
  have bound := P.lower positive good (branch S c.val j.val) runAt
  unfold inversionProbability at bound
  rw [branch_at] at bound
  exact bound

/-- The fixed public cutoff and per-copy guarantee yield the extraction
certificate for the original-weight padded mixture. -/
theorem extraction (exponent : ℕ)
    (cutoff : 2*ε ≤ τ/rep) (gain_nonneg : 0 ≤ gain S n)
    (budget : inversePower n exponent ≤ ε * gain S n) :
    V19PublicModel.Extraction f S.pooled n (V19OrderedPublic.forcedAverage I f n p) τ
      (inversePower n exponent) :=
  V19PublicModel.Extraction.fixed I S.read p rfl ε (gain S n) gain_nonneg
    (fun c j => (S.endpoint n h c j).pair_le_one) (copy_lower S n h) rfl cutoff budget

private abbrev calibratedGain :=
  (V19FixedCHVBudget.epsilonQ n a : ℝ)^2 / (V19SourceBudget.denominator n (d n) (C n) : ℝ) -
    1 / (V19FixedCHVBudget.range d n a (C n) : ℝ)

/-- The public polynomial calibration supplies the three numerical fields of
the certificate for the fixed family. -/
theorem ofCalibration (exponent : ℕ)
    (thresholdFloor : inversePower n a ≤ τ/rep)
    (fingerprintFloor : (inversePower n a)^2 / (8 * (V19SourceBudget.denominator n (d n) (C n) : ℝ)) ≤
      calibratedGain (d := d) (a := a) (C := C) n)
    (outputFloor : inversePower n exponent ≤ ε * calibratedGain (d := d) (a := a) (C := C) n) :
    V19PublicModel.Extraction f S.pooled n (V19OrderedPublic.forcedAverage I f n p) τ
      (inversePower n exponent) := by
  have same : calibratedGain (d := d) (a := a) (C := C) n = gain S n := by
    unfold calibratedGain gain
    rw [V19FixedCHVBudget.epsilon_cast,V19SourceBudget.cast_denominator]
    rfl
  have cutoff : 2*ε ≤ τ/rep := by linarith only [thresholdFloor]
  have gain_nonneg : 0 ≤ gain S n := by
    rw [← same]
    exact (div_nonneg (sq_nonneg _) (by positivity)).trans fingerprintFloor
  exact extraction S n h exponent cutoff gain_nonneg (by simpa only [same] using outputFloor)

end
end OwfCommit.V19FixedCHVExtraction
