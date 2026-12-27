import OwfCommit.Circuits.MeasuredPrograms.Born
import OwfCommit.Simulation.BranchWeights.Match
import OwfCommit.Circuits.Realization.PhysicalReadout

/-! Acceptance of a coherent schedule at the level of operators on the entire private input register. -/
namespace OwfCommit.GuessCircuitPaths

open ClassicalInteraction Matrix FiniteGateSet
open MeasuredProgramPlan (Plan eval Bounded detect)
open SimulationBranchSpec (Realization)
open SimulationBranchColumns (Path index amplitude success success_eq)
open SimulationBranchTree (traces)
open MeasuredProgramPaths (pathValue)
open PhysicalReadout (Dilation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AdaptivePath (Tree)
open SimulationBranchTree (selected)
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open private OwfCommit.SimulationBranchTree.selected_step from OwfCommit.Simulation.BranchWeights.Tree

variable {d k c t : ℕ}

def yes (b : Bool) : Operator d := if b then 1 else 0

def scheduled (P : Bits c → Plan Bool d k) := fun x => detect (P x) id

def effect (P : Bits c → Plan Bool d k) (t : ℕ) : Operator d :=
  ((2 : ℝ)^c)⁻¹ • ∑ x, eval (P x) t [] yes

def picked (P : Plan Bool d k) (T : Tree (List (Bits k)) d) :=
  ∑ a : T.Path, (selected (detect P id) T a)ᴴ * selected (detect P id) T a

theorem single (P : Plan Bool d k) (n : ℕ) (h : List (Bits k)) :
    eval P n h yes = picked P (traces (detect P id) n h) := by
  induction n generalizing h with
  | zero =>
    rw [eval,traces,picked]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    cases b : P.output h <;> simp [yes,selected,detect,Tree.outcome,Tree.product,b]
  | succ n ih =>
    rw [eval,traces]
    simp only [detect]
    cases hw : P.word h with
    | none => exact ih _
    | some W =>
      rw [picked]
      let T := fun i : Fin (2^W.env) =>
        traces (detect P id) n (h ++ [pad k ((basis W.env).symm i)])
      change (∑ _ : Fin (2^W.env), _) = ∑ _ : (i : Fin (2^W.env)) × (T i).Path, _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,picked,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [OwfCommit.SimulationBranchTree.selected_step,Matrix.conjTranspose_mul,Matrix.mul_assoc,
        slice,detect]

theorem scale (A : Operator d) (c : ℕ) :
    ((invSqrtTwo^c : ℂ) • A)ᴴ * ((invSqrtTwo^c : ℂ) • A) =
      ((2 : ℝ)^c)⁻¹ • (Aᴴ * A) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    AdaptiveFairDraw.amplitude_square,Complex.coe_smul]

theorem mass (P : Bits c → Plan Bool d k) (t : ℕ) :
    (∑ p : Path (scheduled P) t, (success p)ᴴ * success p) = effect P t := by
  rw [Fintype.sum_sigma,effect,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [single,picked,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact scale _ c

end
end OwfCommit.GuessCircuitPaths
