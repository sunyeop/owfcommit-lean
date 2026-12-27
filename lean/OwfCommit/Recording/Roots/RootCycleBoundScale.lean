import OwfCommit.Binding.WorkspaceContinuation
import OwfCommit.Quantum.PurifiedReadoutLaw

/-! Transport a normalized grouped root bound to the original
subnormalized recorder prefix, including its untouched reference. -/
namespace OwfCommit.RootCycleBoundScale

open Matrix ClassicalInteraction ProverInstruments RecorderInstrument
open SourceRootReadout RecorderRepairCost
open scoped Classical ComplexOrder
noncomputable section

open private OwfCommit.WorkspaceContinuation.extend_mul_entry
  OwfCommit.WorkspaceContinuation.mul_extend_adjoint_entry from OwfCommit.Binding.WorkspaceContinuation
open private OwfCommit.GroupedRepair.prob from OwfCommit.Recording.GroupedRepair
open private OwfCommit.RecorderRepairCost.cycle_loss_at from OwfCommit.Recording.RecorderRepairCost

variable {C Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] [DecidableEq A] {d r : ℕ}
  {P : C → Plan Ω E A d}

private theorem reduced_branch {Y : Type} [Fintype Y] (K : Instrument Y d) (y : Y)
    (ρ : JointOperator d r) : reduced (K.branch y ρ) = branchOperator K y (reduced ρ) := by
  ext a b : 1
  simp only [reduced, Instrument.branch, branchOperator, Matrix.sum_apply, Matrix.submatrix_apply,
    OwfCommit.WorkspaceContinuation.mul_extend_adjoint_entry, OwfCommit.WorkspaceContinuation.extend_mul_entry,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.submatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The original joint prefix gives the same grouped score after tracing
out the untouched reference. This traces out the reference only. -/
theorem groupedSuccess_reduced (R : Program P) (S : C → Ω → Finset A)
    (c : C) (ω : Ω) (ρ : JointOperator d r) :
    groupedSuccess R S c ω ρ = groupedSuccess R S c ω (unitReference (reduced ρ)) := by
  unfold groupedSuccess GroupedRepair.score OwfCommit.GroupedRepair.prob GroupedRepair.repaired
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
  conv_lhs =>
    rw [branch_trace_reduced (R.guess c ω) true]
    simp only [reduced_branch]
  simp only [unitReference_branch]

private theorem success_smul (G : Instrument Bool d) (s : ℝ) (ρ : JointOperator d r) :
    success G (s • ρ) = s * success G ρ := by
  simp only [success, InstrumentComposition.branch_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]

private theorem groupedSuccess_smul (R : Program P) (S : C → Ω → Finset A)
    (c : C) (ω : Ω) (s : ℝ) (ρ : JointOperator d r) :
    groupedSuccess R S c ω (s • ρ) = s * groupedSuccess R S c ω ρ := by
  simp only [groupedSuccess, GroupedRepair.score, GroupedRepair.repaired, OwfCommit.GroupedRepair.prob,
    InstrumentComposition.branch_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Finset.mul_sum]

/-- A normalized grouped estimate bound scales with the original
positive branch weight. Zero-weight branches have zero score. -/
theorem grouped_le_of_state (R : Program P) (S : C → Ω → Finset A) (c : C) (ω : Ω) (rate : ℝ)
    (normalized : ∀ σ : State d, success (R.guess c ω) (unitReference σ.density) -
      groupedSuccess R S c ω (unitReference σ.density) ≤ rate)
    (ρ : JointOperator d r) (positive : ρ.PosSemidef) :
    success (R.guess c ω) ρ - groupedSuccess R S c ω ρ ≤ rate * ρ.trace.re := by
  have traceReal : ρ.trace = (ρ.trace.re : ℂ) :=
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp positive.trace_nonneg).2.symm)
  by_cases zero : ρ.trace.re = 0
  · have zeroMatrix : ρ = 0 := positive.trace_eq_zero_iff.mp (by rw [traceReal, zero, Complex.ofReal_zero])
    simp [zeroMatrix, success, groupedSuccess, GroupedRepair.score, GroupedRepair.repaired, OwfCommit.GroupedRepair.prob]
  · let s := ρ.trace.re
    have nonneg : 0 ≤ s := (Complex.nonneg_iff.mp positive.trace_nonneg).1
    have traceOne : (s⁻¹ • reduced ρ).trace = 1 := by
      rw [Matrix.trace_smul, Complex.real_smul, PurifiedReadoutLaw.reduced_trace, traceReal,
        ← Complex.ofReal_mul, inv_mul_cancel₀ zero, Complex.ofReal_one]
    let σ : State d := ⟨s⁻¹ • reduced ρ, (reduced_pos ρ positive).smul (inv_nonneg.mpr nonneg), traceOne⟩
    have recover : unitReference (reduced ρ) = s • unitReference σ.density := by
      ext a b : 1
      change reduced ρ a.1 b.1 = (s • (s⁻¹ • reduced ρ)) a.1 b.1
      rw [smul_smul, mul_inv_cancel₀ zero, one_smul]
    unfold success at normalized ⊢
    rw [branch_trace_reduced (R.guess c ω) true, groupedSuccess_reduced R S c ω ρ, recover]
    change success (R.guess c ω) (s • unitReference σ.density) -
      groupedSuccess R S c ω (s • unitReference σ.density) ≤ rate * s
    rw [success_smul, groupedSuccess_smul, ← mul_sub, mul_comm rate s]
    exact mul_le_mul_of_nonneg_left (normalized σ) nonneg

/-- Passage from the grouped score to the actual cycle uses exactly the
outside mass of the original trial at this same input prefix. -/
theorem cycle_le_of_grouped (R : Program P) (S : C → Ω → Finset A) (c : C) (ω : Ω)
    (rate : ℝ) (ρ : JointOperator d r) (positive : ρ.PosSemidef)
    (grouped : success (R.guess c ω) ρ - groupedSuccess R S c ω ρ ≤ rate * ρ.trace.re) :
    success (R.guess c ω) ρ - ∑ z : E × Option A, success (R.guess c ω) (((P c).cycle ω).branch z ρ) ≤
      rate * ρ.trace.re + cycleOutside (P c) (S c ω) ω ρ :=
  OwfCommit.RecorderRepairCost.cycle_loss_at c ω ρ positive rate grouped

end
end OwfCommit.RootCycleBoundScale
