import OwfCommit.Simulation.BranchWeights.Match
import OwfCommit.Circuits.AdaptiveControl.AdaptiveFairDraw
import OwfCommit.Simulation.RejectedRounds.Columns

/-! The successful branch of a physically realized schedule is exactly
the uniform average over its fair inputs, also on joint input operators. -/
namespace OwfCommit.SimulationBranch

open ClassicalInteraction Matrix KrausEquality FiniteGateSet
open RoundSchedulePlan (Plan eval)
open SimulationBranchSpec (Realization)
open SimulationBranchTree (traces selected eval_paths)
open SimulationBranchColumns (Path index success)
open SimulationBranchMatch (matched)
open RejectedRoundColumns (Accurate exact_of_action)
open AdaptivePath (Tree)
open scoped Classical Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality

variable {d c k t r : ℕ} {W : PhysicalWorkspace.Program d}
    {P : Bits c → Plan d k}

private theorem weight (c : ℕ) (A : Operator d) (ρ : JointOperator d r) :
    extendReference d r ((invSqrtTwo^c : ℂ) • A) * ρ *
      (extendReference d r ((invSqrtTwo^c : ℂ) • A))ᴴ =
    ((2 : ℝ)^c)⁻¹ • (extendReference d r A * ρ * (extendReference d r A)ᴴ) := by
  rw [map_smul, Matrix.conjTranspose_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, AdaptiveFairDraw.amplitude_square]
  ext i j : 1
  simp [Matrix.smul_apply, Complex.real_smul]

/-- All fine outcomes are summed inside their own fixed fair draw. -/
theorem reference (valid : W.Preserves) (R : Realization W P t) (ρ : JointOperator d r) :
    referenceAction (matchedKraus (W.circuit valid)) ρ =
      ((2 : ℝ)^c)⁻¹ • ∑ x : Bits c, eval (P x) t [] ρ := by
  rw [matched valid R,reference_eq_of_matrixUnits (Tree.padded (index R) success) success
    (fun _ _ => Tree.padded_action (index R) success _)]
  change (∑ p : Path P t, extendReference d r (success p) * ρ *
    (extendReference d r (success p))ᴴ) = _
  rw [Fintype.sum_sigma,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [eval_paths,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact weight c (selected (P x) (traces (P x) t []) p) ρ

/-- Read the only reference block of a one-dimensional extension. -/
def privateBlock (ρ : JointOperator d 1) : Operator d :=
  ρ.submatrix (fun i => (i,0)) (fun j => (j,0))

private theorem block_action {ι : Type} [Fintype ι] (K : ι → Operator d) (σ : Operator d) :
    privateAction K σ = privateBlock (referenceAction K (σ ⊗ₖ (1 : Operator 1))) := by
  have tensor : referenceAction K (σ ⊗ₖ (1 : Operator 1)) =
      privateAction K σ ⊗ₖ (1 : Operator 1) := OwfCommit.KrausEquality.action_tensor K σ 1
  rw [tensor]
  ext i j : 1
  simp [privateBlock]

private theorem block_mean (f : Bits c → JointOperator d 1) :
    privateBlock (((2 : ℝ)^c)⁻¹ • ∑ x, f x) =
      ((2 : ℝ)^c)⁻¹ • ∑ x, privateBlock (f x) := by
  ext i j : 1
  simp [privateBlock,Matrix.sum_apply,Matrix.smul_apply]

theorem private_action (valid : W.Preserves) (R : Realization W P t) (σ : Operator d) :
    privateAction (matchedKraus (W.circuit valid)) σ =
      ((2 : ℝ)^c)⁻¹ • ∑ x : Bits c,
        privateBlock (eval (P x) t [] (σ ⊗ₖ (1 : Operator 1))) := by
  rw [block_action,reference valid R,block_mean]

theorem agreement (I : Instrument Bool d) (valid : W.Preserves) (R : Realization W P t)
    (law : ∀ ρ : JointOperator d 1, I.branch true ρ =
      ((2 : ℝ)^c)⁻¹ • ∑ x : Bits c, eval (P x) t [] ρ) (σ : Operator d) :
    privateAction (I.kraus true) σ = privateAction (matchedKraus (W.circuit valid)) σ := by
  rw [block_action,block_action,reference valid R]
  exact congrArg privateBlock (law _)

/-- A native branch law at reference dimension one suffices for the
exact matched-column certificate at every nonnegative tolerance. -/
theorem accurate (I : Instrument Bool d) (valid : W.Preserves) (R : Realization W P t)
    {ε : ℝ} (pos : 0 ≤ ε)
    (law : ∀ ρ : JointOperator d 1, I.branch true ρ =
      ((2 : ℝ)^c)⁻¹ • ∑ x : Bits c, eval (P x) t [] ρ) :
    Accurate I W valid ε :=
  exact_of_action I W valid pos (fun _ _ => agreement I valid R law _)

end
end OwfCommit.SimulationBranch
