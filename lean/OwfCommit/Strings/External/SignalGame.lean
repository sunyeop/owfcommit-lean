import OwfCommit.Strings.External.SignalBase
import OwfCommit.Strings.External.BatchOpening
import OwfCommit.Strings.External.Positive
import OwfCommit.Circuits.Frontier.StringGame

/-!
# Sequential commitments with an explicit classical input

The security parameter determines the width and the program.
The first call receives the unary public value in the classical
control register. No truncation is used in this game.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Result Uniform test batch)
open SharedOpening (blankState)
open StackProgramUnary (ones)
open LengthBridge (Response Agrees resize)
open LengthPositive (positive)
open NPStreamGraphScore (scoreMean)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2800

variable (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (n s : ℕ)

/-- Distribution of the transcript, private control and retained state
after `m n` sessions starting from the full unary word `1^s`. -/
def law : PMF (Result A n) :=
  batch P A n (m n) (([],ones s),blankState 0)

def gap : ℝ :=
  scoreMean (law P A n s) (fun y => (test P A n y.1 y.2).signedGap P n)

/-- The sender receives `1^(g n)` before the first of `m n` sessions.
Each fixed uniform sender must have negligible absolute gap. -/
def Binding (P : BitProtocol) (m g : ℕ → ℕ) : Prop :=
  ∀ B : Sender m, Uniform B →
    Negligible (fun n => ENNReal.ofReal |gap P B n (g n)|)

/-- An empty initial word recovers the ordinary sequential string gap. -/
theorem gap_zero_input : gap P A n 0 = StringCommitment.gap P A n := rfl

/-- Bound the square of the signed gap by a sum of nonnegative coordinate
scores under the same distribution of committed states. -/
theorem gap_sq_le_sum_scores :
    (gap P A n s)^2 ≤ 2 * (m n : ℝ) *
      ∑ i : Fin (m n), scoreMean (law P A n s) (fun z => positive P A n z.1 z.2 i) := by
  have fin : (law P A n s).support.Finite := TerminalCircuitPaths.finite _ _ [] _
  exact LengthPositive.mean_square (law P A n s) fin (fun z => (test P A n z.1 z.2).signedGap P n)
    (fun i z => positive P A n z.1 z.2 i) (2 * (m n : ℝ))
    (fun z => LengthPositive.test_square P A n z.1 z.2)

theorem resize_gap (R : Response A) (e : Agrees A R) (a : Uniform A) :
    gap P A n s = gap P (resize A R (fun _ => m n)) n s := by
  rw [gap,gap,law,law,LengthBatch.batch_resize P A R (fun _ => m n) n _ _ a]
  apply congrArg (scoreMean _)
  funext y
  exact congrArg (fun T : StringOpening.Test (m n) => T.signedGap P n)
    (LengthBatch.restrict_original P A R (fun _ => m n) n y.1 y.2 le_rfl e).symm

namespace Circuit
open FrontierCircuit.Strings (trial)

variable (B : CircuitStringCommitment.Sender m)

/-- The circuit experiment starts with the same unary control word and
blank quantum register as the machine experiment. -/
def law : PMF (CircuitStringCommitment.Result B n) :=
  FrontierCircuit.Strings.batch P B n (([],ones s),blankState 0) (m n)

def gap : ℝ := scoreMean (law P n s B) (fun x => (trial P B n x).signedGap P n)

/-- Circuit binding for count `m n` and initial unary input `g n`.
The same uniform circuit family is used at every security parameter. -/
def Binding (P : BitProtocol) (m g : ℕ → ℕ) : Prop :=
  ∀ B : CircuitStringCommitment.Sender m, FrontierCircuit.Strings.Uniform B →
    Negligible (fun n => ENNReal.ofReal |gap P n (g n) B|)

/-- Compilation preserves both the joint distribution at the end of the
commitment phase and the signed opening gap for every initial input. -/
theorem compile_preserves_law_and_gap (u : FrontierCircuit.Strings.Uniform B) :
    law P n s B = PublicLength.law P B.compile n s ∧
      gap P n s B = PublicLength.gap P B.compile n s := by
  have b := ((FrontierCircuit.Strings.uniform_iff B).mp u).uniform
  have e : law P n s B = PublicLength.law P B.compile n s :=
    (FrontierCircuit.Strings.batch_eq P B n _ _).trans
      (CircuitStringCommitment.batch_eq P B n b _ _)
  refine ⟨e,?_⟩
  rw [gap,PublicLength.gap,e]
  apply congrArg (scoreMean _)
  funext y
  rw [FrontierCircuit.Strings.trial_eq,CircuitStringCommitment.trial_eq]

end Circuit
end
end OwfCommit.PublicLength
