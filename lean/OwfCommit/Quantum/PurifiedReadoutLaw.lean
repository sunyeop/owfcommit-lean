import OwfCommit.Recording.SourceRootReadout

/-! The probabilities of a fixed physical readout depend only on the input
density on its system. The reference can have any finite dimension. -/
namespace OwfCommit.PurifiedReadoutLaw

open ClassicalInteraction Matrix RewindCircuit SourceRootReadout
open scoped Classical ComplexOrder ENNReal InnerProductSpace Kronecker
noncomputable section

variable {d r s : ℕ} {Y : Type} [Fintype Y]

/-- Complete classical branch law of the supplied local instrument. Its
outcome can retain every measured label, including public failure. -/
def law (I : Instrument Y d) (ρ : JointOperator d r) (positive : ρ.PosSemidef)
    (normalized : ρ.trace = 1) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (I.branch y ρ).trace.re) (by
    have nonneg (y : Y) : 0 ≤ (I.branch y ρ).trace.re :=
      (Complex.nonneg_iff.mp (I.branch_pos y positive).trace_nonneg).1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => nonneg y), ← Complex.re_sum,
      I.sum_branch_trace, normalized, Complex.one_re, ENNReal.ofReal_one])

/-- The same instrument yields the same complete outcome law for any
joint inputs with the same reduced density. -/
theorem law_eq_of_reduced (I : Instrument Y d) {ρ : JointOperator d r} {σ : JointOperator d s}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (normρ : ρ.trace = 1) (normσ : σ.trace = 1)
    (same : reduced ρ = reduced σ) : law I ρ hρ normρ = law I σ hσ normσ := by
  ext y
  simp only [law, PMF.ofFintype_apply]
  rw [branch_trace_reduced I y ρ, branch_trace_reduced I y σ, same]

omit [Fintype Y] in
/-- Pure density in the product coordinates used by the local instrument. -/
def pureDensity (ψ : OpeningSpace (d*r)) : JointOperator d r :=
  let v (i : Fin d × Fin r) := ψ (finProdFinEquiv i)
  Matrix.vecMulVec v (star v)

omit [Fintype Y] in
theorem pureDensity_pos (ψ : OpeningSpace (d*r)) : (pureDensity ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

omit [Fintype Y] in
theorem reduced_pureDensity (ψ : OpeningSpace (d*r)) : reduced (pureDensity ψ) = densityOf ψ := by
  ext i j : 1
  rw [densityOf, Matrix.mul_apply]
  simp only [reduced, pureDensity, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, Pi.star_apply]
  rfl

omit [Fintype Y] in
theorem reduced_trace (ρ : JointOperator d r) : (reduced ρ).trace = ρ.trace := by
  rw [reduced, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype Y] in
theorem pureDensity_normalized (ψ : OpeningSpace (d*r)) (unit : ‖ψ‖ = 1) : (pureDensity ψ).trace = 1 := by
  rw [← reduced_trace, reduced_pureDensity, densityOf_trace, unit]
  norm_num

def pureLaw (I : Instrument Y d) (ψ : OpeningSpace (d*r)) (unit : ‖ψ‖ = 1) : PMF Y :=
  law I (pureDensity ψ) (pureDensity_pos ψ) (pureDensity_normalized ψ unit)

/-- Changing the purification, even its reference dimension, preserves the
full readout PMF for the fixed physical instrument. -/
theorem pureLaw_eq_of_density (I : Instrument Y d)
    (ψ : OpeningSpace (d*r)) (φ : OpeningSpace (d*s)) (unitψ : ‖ψ‖ = 1) (unitφ : ‖φ‖ = 1)
    (same : densityOf ψ = densityOf φ) : pureLaw I ψ unitψ = pureLaw I φ unitφ := by
  apply law_eq_of_reduced
  simpa only [reduced_pureDensity] using same

variable {e : ℕ}

/-- Apply a supplied local initializer, such as a fixed blank workspace,
while leaving the reference untouched. -/
def initializedDensity (J : Rect d e) (ρ : JointOperator d r) : JointOperator e r :=
  let gate := J ⊗ₖ (1 : Operator r)
  gate * ρ * gateᴴ

theorem reduced_initialize (J : Rect d e) (ρ : JointOperator d r) :
    reduced (initializedDensity J ρ) = J * reduced ρ * Jᴴ := by
  let gate := J ⊗ₖ (1 : Operator r)
  have entry (i : Fin e) (j : Fin d) (u v : Fin r) :
      gate (i,u) (j,v) = if u = v then J i j else 0 := by
    change J i j * (1 : Operator r) u v = _
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  have left (i : Fin e) (j : Fin d) (u v : Fin r) :
      (gate * ρ) (i,u) (j,v) = ∑ k, J i k * ρ (k,u) (j,v) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [entry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have paired (i j : Fin e) (u : Fin r) :
      (initializedDensity J ρ) (i,u) (j,u) =
        ∑ l : Fin d, (∑ k : Fin d, J i k * ρ (k,u) (l,u)) * star (J j l) := by
    change (gate * ρ * gateᴴ) (i,u) (j,u) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [left, Matrix.conjTranspose_apply, entry, apply_ite star, star_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ext i j : 1
  calc
    _ = ∑ u : Fin r, ∑ l : Fin d, ∑ k : Fin d, J i k * ρ (k,u) (l,u) * star (J j l) := by
      simp only [reduced, Matrix.sum_apply, Matrix.submatrix_apply, paired, Finset.sum_mul]
    _ = ∑ l : Fin d, ∑ k : Fin d, ∑ u : Fin r, J i k * ρ (k,u) (l,u) * star (J j l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := by
      simp only [reduced, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.submatrix_apply, Finset.sum_mul, Finset.mul_sum]

private theorem trace_initialize (J : Rect d e) (isometry : Jᴴ * J = 1) (ρ : JointOperator d r) :
    (initializedDensity J ρ).trace = ρ.trace := by
  rw [← reduced_trace, reduced_initialize, Matrix.trace_mul_cycle, isometry, Matrix.one_mul, reduced_trace]

def initializedPureLaw (J : Rect d e) (isometry : Jᴴ * J = 1) (I : Instrument Y e)
    (ψ : OpeningSpace (d*r)) (unit : ‖ψ‖ = 1) : PMF Y :=
  law I (initializedDensity J (pureDensity ψ)) ((pureDensity_pos ψ).mul_mul_conjTranspose_same _)
    ((trace_initialize J isometry _).trans (pureDensity_normalized ψ unit))

/-- The complete classical readout of the same initialized physical gates
has the same law for every purification of the original input density. -/
theorem initializedPureLaw_eq_of_density (J : Rect d e) (isometry : Jᴴ * J = 1) (I : Instrument Y e)
    (ψ : OpeningSpace (d*r)) (φ : OpeningSpace (d*s)) (unitψ : ‖ψ‖ = 1) (unitφ : ‖φ‖ = 1)
    (same : densityOf ψ = densityOf φ) :
    initializedPureLaw J isometry I ψ unitψ = initializedPureLaw J isometry I φ unitφ := by
  apply law_eq_of_reduced
  simp only [reduced_initialize, reduced_pureDensity, same]

end
end OwfCommit.PurifiedReadoutLaw
