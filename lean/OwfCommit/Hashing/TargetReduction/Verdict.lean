import OwfCommit.Hashing.TargetReduction.VerdictMath
import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Recording.RepairOperations.Cap
import OwfCommit.Recording.RootCircuit.Slot
import OwfCommit.Recording.TrialSubspace.Native

/-! Uniform controllers for both repair verdicts, computed directly from the estimator's measured label. -/
namespace OwfCommit.TargetReductionVerdict

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmPredicate (Checks iteWord natEq natLt transfer)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open TargetReductionSchedule (Num)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves)
open HeavyInstalledEstimate (rawValue)
open PublicRepairSchedule (η)
open RepairOperation (label)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open TargetReductionVerdictMath (Bin score criterion)

variable {X : Type} {r pairs fuel d k t : X → ℕ} {u : X → Word}

theorem count (z : ∀ i, Option (Bin (pairs i))) (H : Fits r u) (P : Num r u pairs)
    (Z : Computes r u (fun i => label (z i))) :
    Num r u (fun i => score (pairs i) (z i)) := by
  apply ResponseSamplerOption.byCode
    (e := fun i (a : Bin (pairs i)) => ones a.val) (o := z) H Z
  · intro Y a y eq A
    apply numEq (a := fun j => (y j).val) A
    intro j
    simp only [eq j,score]
  · intro Y a eq
    apply numEq ((plus H P (number H 1)).restrict a)
    intro j
    simp only [eq j,score]

private theorem leCode {a b : X → ℕ} (H : Fits r u) (A : Num r u a) (B : Num r u b) :
    Checks r u (fun x => a x ≤ b x) :=
  transfer (WordAlgorithmPredicate.not H (natLt H B A)) (fun _ => not_lt)

theorem compare (s z : ∀ i, Option (Bin (pairs i))) (H : Fits r u)
    (P : Num r u pairs) (F : Num r u fuel)
    (S : Computes r u (fun i => label (s i))) (Z : Computes r u (fun i => label (z i))) :
    Computes r u (fun i =>
      [RootCircuitSlot.good (rawValue (pairs i)) (η (fuel i)/2) (s i) (z i)]) := by
  have A := count z H P Z
  have B := count s H P S
  have D := plus H P (number H 1)
  have C := WordAlgorithmPredicate.and H
    (leCode H (times H A F) (plus H (times H B F) D))
    (leCode H (times H B F) (plus H (times H A F) D))
  apply (iteWord H (natEq H F (number H 0)) (natEq H A B) C).output
  intro i
  by_cases h : fuel i = 0 <;> simp [RootCircuitSlot.good,criterion,h]

variable {B : ∀ i, Plan (Option (Bin (pairs i))) (d i) (k i)}

theorem fresh (s : ∀ i, Option (Bin (pairs i))) (_H : Fits r u)
    (P : Num r u pairs) (F : Num r u fuel) (Z : Computes r u (fun i => label (s i)))
    (S : Serves r u B t (fun _ => label)) :
    Serves r u B t (fun i y => [RootCircuitSlot.good
      (rawValue (pairs i)) (η (fuel i)/2) (s i) y]) where
  command := S.command
  output := by
    intro Y q v a h G D eq
    exact compare (pairs := fun j => pairs (a j)) (fun j => s (a j))
      (fun j => (B (a j)).output (h j)) G.fit (G.get P) (G.get F) (G.get Z) (S.output a h G D eq)

theorem source (a : ∀ i, Bin (pairs i)) (H : Fits r u)
    (P : Num r u pairs) (F : Num r u fuel) (A : Num r u (fun i => (a i).val))
    (S : Serves r u B t (fun _ => label)) :
    Serves r u B t (fun i y => [TrialSubspace.sourceAccept (pairs i) (fuel i) (a i) y]) :=
  fresh (fun i => some (a i)) H P F (cat H (literal H [true]) A) S

end
end OwfCommit.TargetReductionVerdict
