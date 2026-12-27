import OwfCommit.Strings.External.SessionGap
import OwfCommit.Strings.External.Average
import OwfCommit.Strings.External.ArmGap
import OwfCommit.Strings.External.ArmUniform
import OwfCommit.Strings.External.BatchOpening
import OwfCommit.Strings.External.Reflect
import OwfCommit.Strings.External.Positive

/-!
# One bit sender for every length up to a common bound

Sample a position before interacting with the external receiver. After the
interaction, use fresh random bits to select a length that includes this
position. The coherent comparison gives a nonnegative signed gap for each
valid pair. Keeping the terms for a single length therefore gives a lower
bound on the average.
-/
namespace OwfCommit.LengthPool

open StringCommitment (Sender Uniform Public Generated gap indexWidth committed)
open LengthBridge (resize Response)
open NPStreamGraphScore (scoreMean)
open LengthTail (Length)
open LengthAverage (mean)
open LengthPositive (positive)
open SharedOpeningProgram (Hardware)
open FixedExecution (execution)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3000

variable (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (R : Response A) (U : ℕ → ℕ) (n : ℕ)

/-- Expected nonnegative score at position `i` in a run of `l` sessions.
The index type ensures that the selected position occurs in this run. -/
def term (i : Fin (U n)) (l : Length (U n) i.val) : ℝ :=
  scoreMean (committed P (resize A R (fun _ => l.val)) n)
    (fun y => positive P (resize A R (fun _ => l.val)) n y.1 y.2 ⟨i.val,l.property.1⟩)

/-- Mean over the two random tapes. Padding positions contribute zero.
At a real position, the length draw is clamped to the admissible interval. -/
def loss : ℝ := mean (U n) (term P A R U n)

theorem nonnegative (i : Fin (U n)) (l : Length (U n) i.val) :
    0 ≤ term P A R U n i l :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
    (LengthPositive.positive_nonneg _ _ _ _ _ _)

/-- The mean is exactly the signed gap of one uniform hardware sender. -/
theorem exists_bit_sender_with_pooled_gap (ok : Public P) (a : Uniform A) (b : Uniform (resize A R U))
    (M : Generated U) :
    ∃ B : Hardware, ∀ n, (execution.openingTest P B n).signedGap P n = loss P A R U n := by
  let W := LengthReflect.implementation a
  let arm : LengthSession.Arms (resize A R U) :=
    fun n i l x => LengthArm.arm P A R W n i l x
  obtain ⟨B,h⟩ := LengthSession.compiled_gap ok b M arm
    (LengthArm.generated P A R W U ok a b)
  refine ⟨B, fun n => (h n).trans ?_⟩
  apply congrArg (mean (U n))
  funext i l
  rw [LengthBatch.committed P A R U n l.val a, term]
  apply congrArg (scoreMean _)
  funext z
  exact LengthArm.gap P A R W n i l z.1 z.2

/-- Recover a bound for each individual length by undoing the two uniform
draws and using the sum of the nonnegative coordinate scores. -/
theorem gap_sq_le_pooled_gap (l : ℕ) (le : l ≤ U n) :
    (gap P (resize A R (fun _ => l)) n)^2 ≤
      2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^2 * loss P A R U n :=
  LengthAverage.square (U n) (term P A R U n) (nonnegative P A R U n) l le _
    (LengthPositive.gap_square P (resize A R (fun _ => l)) n)

end
end OwfCommit.LengthPool
