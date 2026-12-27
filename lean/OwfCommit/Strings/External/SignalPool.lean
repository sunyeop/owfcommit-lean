import OwfCommit.Strings.External.SignalGame
import OwfCommit.Strings.External.SignalScore
import OwfCommit.Strings.External.SignalAverage
import OwfCommit.Strings.External.SignalWiden
import OwfCommit.Strings.External.ArmGap
import OwfCommit.Strings.External.ArmUniform
import OwfCommit.Strings.External.Reflect

/-!
# A single one-bit sender for all lengths and initial public values

Each arm has nonnegative gap even with the public input fixed. The
three independent draws therefore bound every pair of public values
and lengths, including choices made outside the uniform generator.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Uniform Public Generated indexWidth batch Index)
open SharedOpening (blankState)
open LengthBridge (resize Response Agrees extend_sender)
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

/-- Expected nonnegative coordinate score for a fixed input, selected
position and count. The count must include the selected position. -/
def term (s : Index U n) (i : Fin (U n)) (l : Length (U n) i.val) : ℝ :=
  scoreMean (batch P (resize A R U) n l.val (row A n s.val,blankState 0))
    (fun y => positive P (resize A R (fun _ => l.val)) n y.1 y.2 ⟨i.val,l.property.1⟩)

/-- At a fixed input, average over positions and over a fresh random tape
for choosing a count that includes each real position. -/
def value (s : Index U n) : ℝ := mean (U n) (term P A R U n s)

/-- Average over all three draws, including the initial public value. -/
def loss : ℝ := scoreMean (StringCommitment.choose U n) (value P A R U n)

theorem nonnegative (s : Index U n) (i : Fin (U n)) (l : Length (U n) i.val) :
    0 ≤ term P A R U n s i l :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
    (LengthPositive.positive_nonneg _ _ _ _ _ _)

theorem value_nonnegative (s : Index U n) : 0 ≤ value P A R U n s :=
  LengthAverage.mean_nonneg _ _ (nonnegative P A R U n s)

theorem loss_nonnegative : 0 ≤ loss P A R U n :=
  tsum_nonneg fun s => mul_nonneg ENNReal.toReal_nonneg (value_nonnegative P A R U n s)

/-- One uniform bit sender realizes the threefold average exactly as its
signed opening gap at every security parameter. -/
theorem exists_bit_sender_with_pooled_gap (ok : Public P) (a : Uniform A) (b : Uniform (resize A R U))
    (M : Generated U) :
    ∃ B : Hardware, ∀ n, (execution.openingTest P B n).signedGap P n = loss P A R U n := by
  let W := LengthReflect.implementation a
  let arm : LengthSession.Arms (resize A R U) :=
    fun n i l x => LengthArm.arm P A R W n i l x
  obtain ⟨B,h⟩ := compiled_gap ok b M arm
    (LengthArm.generated P A R W U ok a b)
  refine ⟨B, fun n => (h n).trans ?_⟩
  apply congrArg (scoreMean (StringCommitment.choose U n))
  funext s
  apply congrArg (mean (U n))
  funext i l
  rw [term]
  apply congrArg (scoreMean _)
  funext z
  exact LengthArm.gap P A R W n i l z.1 z.2

/-- When the public word fits in classical control, keep only the
nonnegative terms for the specified input and count. Restoring the
normalization of the three uniform tapes costs the cube of the padded
range size. -/
theorem gap_sq_le_pooled_gap (a : Uniform A) (s l : ℕ) (fit : s ≤ A.cap n)
    (input : s ≤ U n) (le : l ≤ U n) :
    (gap P (resize A R (fun _ => l)) n s)^2 ≤
      2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^3 * loss P A R U n := by
  let j : Index U n := ⟨s,lt_of_le_of_lt input
    (Nat.le_pow_clog Nat.one_lt_two (U n + 1))⟩
  apply pooled n (value P A R U n) (value_nonnegative P A R U n) j
  apply LengthAverage.square (U n) (term P A R U n j)
    (nonnegative P A R U n j) l le
  refine (gap_sq_le_sum_scores P (resize A R (fun _ => l)) n s).trans_eq ?_
  apply congrArg ((2 * (l : ℝ)) * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [law,term,exact_input A n j.val fit,
    LengthBatch.batch_lengths P A R R U (fun _ => l) n _ _ (a.env n)]
  rfl

end
end OwfCommit.PublicLength
