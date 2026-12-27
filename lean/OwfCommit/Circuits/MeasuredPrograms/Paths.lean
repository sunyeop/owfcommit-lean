import OwfCommit.Circuits.MeasuredPrograms.Plan
import OwfCommit.Simulation.BranchWeights.Columns
import OwfCommit.Circuits.AdaptiveControl.AdaptiveFairDraw

/-! Compute an output probability from the products along all fine measurement paths. -/
namespace OwfCommit.MeasuredProgramPaths

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical
open MeasuredProgramPlan (Plan detect probability)
open SimulationBranchTree (traces)
open AdaptivePath (Tree)
open SimulationBranchColumns (Path amplitude history)
open scoped ComplexConjugate
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type} {d k : ℕ} (P : Plan α d k)

abbrev silent := detect P (fun _ => false)

def pathValue {β : Type} (T : Tree β d) (E : β → Operator d) : Operator d :=
  ∑ i : T.Path, (T.product i)ᴴ * E (T.outcome i) * T.product i

theorem expand (n : ℕ) (h : List (Bits k)) (E : α → Operator d) :
    MeasuredProgramPlan.eval P n h E =
      pathValue (traces (silent P) n h) (fun h => E (P.output h)) := by
  induction n generalizing h with
  | zero =>
    rw [MeasuredProgramPlan.eval,traces,pathValue]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    simp [Tree.outcome,Tree.product]
  | succ n ih =>
    rw [MeasuredProgramPlan.eval,traces]
    simp only [silent,detect]
    cases word : P.word h with
    | none => exact ih _
    | some W =>
      let T := fun i : Fin (2^W.env) => traces (silent P) n (h ++ [pad k ((basis W.env).symm i)])
      rw [pathValue]
      change (∑ _ : Fin (2^W.env), _) = ∑ _ : (i : Fin (2^W.env)) × (T i).Path, _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,pathValue,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Tree.product,Tree.outcome,Matrix.conjTranspose_mul,Matrix.mul_assoc,slice,silent,detect]

theorem gram (A : Operator d) (j : Fin d) :
    ((Aᴴ * A) j j).re = ∑ i, ‖A i j‖ ^ 2 := by
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem row (t : ℕ) (y : α) (j : Fin d) :
    probability P t y j = ∑ p : (traces (silent P) t []).Path,
      if P.output ((traces (silent P) t []).outcome p) = y
      then ∑ i, ‖(traces (silent P) t []).product p i j‖^2 else 0 := by
  rw [MeasuredProgramPlan.probability,expand,pathValue,Matrix.sum_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · rw [Matrix.mul_one,gram]
  · simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,Complex.zero_re]

end

end OwfCommit.MeasuredProgramPaths
