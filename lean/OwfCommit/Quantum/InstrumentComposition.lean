import OwfCommit.Model.ClassicalInteraction
import Mathlib.Probability.Distributions.Uniform

/-!
# Composition of quantum instruments

A measured outcome may select the next instrument. The branch formulas sum unnormalized
outputs over intermediate labels and keep the reference register throughout.
-/
namespace OwfCommit.InstrumentComposition

open ClassicalInteraction Matrix
open scoped ComplexOrder ENNReal Kronecker

noncomputable section

variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {d : ℕ}

private abbrev paths (I : Instrument Ω d) (next : Ω → Instrument Ξ d) (z : Ξ) :=
  Σ o, Fin (I.rank o) × Fin ((next o).rank z)

private def pathIndex (I : Instrument Ω d) (next : Ω → Instrument Ξ d) (z : Ξ) :
    paths I next z ≃ Fin (Fintype.card (paths I next z)) := Fintype.equivFin _

private theorem sum_paths (I : Instrument Ω d) (next : Ω → Instrument Ξ d) (z : Ξ)
    {M : Type} [AddCommMonoid M] (f : (o : Ω) → Fin (I.rank o) → Fin ((next o).rank z) → M) :
    (∑ u, let p := (pathIndex I next z).symm u; f p.1 p.2.1 p.2.2) = ∑ o, ∑ j, ∑ k, f o j k := by
  rw [← (pathIndex I next z).sum_comp]
  calc
    _ = ∑ p : paths I next z, f p.1 p.2.1 p.2.2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun o _ => Fintype.sum_prod_type _

/-- Compose two instruments and allow the second instrument to depend on the measured label. -/
def thenBranch (I : Instrument Ω d) (next : Ω → Instrument Ξ d) : Instrument Ξ d where
  rank z := Fintype.card (paths I next z)
  kraus z u := let p := (pathIndex I next z).symm u; (next p.1).kraus z p.2.2 * I.kraus p.1 p.2.1
  complete := by
    simp_rw [sum_paths I next _ (fun o j k => ((next o).kraus _ k * I.kraus o j)ᴴ *
      ((next o).kraus _ k * I.kraus o j))]
    rw [Finset.sum_comm]
    calc
      _ = ∑ o : Ω, ∑ j : Fin (I.rank o), (I.kraus o j)ᴴ *
          (∑ z : Ξ, ∑ k, ((next o).kraus z k)ᴴ * (next o).kraus z k) * I.kraus o j := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
        simp only [Instrument.complete, Matrix.mul_one, I.complete]

private theorem lift_mul {r : ℕ} (A B : Operator d) :
    extendReference d r (A * B) = extendReference d r A * extendReference d r B := by
  change (A * B) ⊗ₖ (1 : Operator r) = (A ⊗ₖ (1 : Operator r)) * (B ⊗ₖ (1 : Operator r))
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem thenBranch_branch (I : Instrument Ω d) (next : Ω → Instrument Ξ d) (z : Ξ) {r : ℕ}
    (ρ : JointOperator d r) : (thenBranch I next).branch z ρ =
      ∑ o, (next o).branch z (I.branch o ρ) := by
  let K (o : Ω) (j : Fin (I.rank o)) (k : Fin ((next o).rank z)) :=
    extendReference d r ((next o).kraus z k * I.kraus o j)
  change (∑ u : Fin (Fintype.card (paths I next z)), let p := (pathIndex I next z).symm u
    K p.1 p.2.1 p.2.2 * ρ * (K p.1 p.2.1 p.2.2)ᴴ) = _
  rw [sum_paths I next z (fun o j k => K o j k * ρ * (K o j k)ᴴ)]
  simp only [Instrument.branch, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  simp only [K, lift_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem sum_probability (μ : PMF Ω) : (∑ o, (μ o).toReal) = 1 := by
  have h : ∑ o, μ o = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional Ω), μ.tsum_coe]
  rw [← ENNReal.toReal_sum (fun o _ => μ.apply_ne_top o), h, ENNReal.toReal_one]

private def amplitude (x : ℝ) : ℂ := (Real.sqrt x : ℂ)

private theorem amplitude_sq (x : ℝ) (hx : 0 ≤ x) :
    star (amplitude x) * amplitude x = (x : ℂ) := by
  rw [amplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- Sample a finite classical label independently of the private state. -/
def sample (μ : PMF Ω) (d : ℕ) : Instrument Ω d where
  rank _ := 1
  kraus o _ := amplitude (μ o).toReal • 1
  complete := by
    simp only [Fintype.sum_unique, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]
    simp_rw [mul_comm (amplitude _), amplitude_sq _ ENNReal.toReal_nonneg]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_probability, Complex.ofReal_one, one_smul]

theorem sample_branch (μ : PMF Ω) (o : Ω) {r : ℕ} (ρ : JointOperator d r) :
    (sample μ d).branch o ρ = (μ o).toReal • ρ := by
  rw [Instrument.branch]
  change (∑ _ : Fin 1, let K := extendReference d r (amplitude (μ o).toReal • (1 : Operator d))
    K * ρ * Kᴴ) = _
  have h (a : ℂ) : extendReference d r (a • (1 : Operator d)) = a • 1 := by
    rw [map_smul]
    change a • ((1 : Operator d) ⊗ₖ (1 : Operator r)) = a • _
    rw [Matrix.one_kronecker_one]
  simp only [h, Fintype.sum_unique, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [amplitude_sq _ ENNReal.toReal_nonneg]
  ext i j : 1
  exact Complex.real_smul.symm

theorem branch_smul (I : Instrument Ω d) (o : Ω) (a : ℝ) {r : ℕ} (ρ : JointOperator d r) :
    I.branch o (a • ρ) = a • I.branch o ρ := by
  simp only [Instrument.branch, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem branch_sum (I : Instrument Ω d) (o : Ω) {r : ℕ} {ι : Type} (s : Finset ι)
    (ρ : ι → JointOperator d r) : I.branch o (∑ j ∈ s, ρ j) = ∑ j ∈ s, I.branch o (ρ j) := by
  simp only [Instrument.branch, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

@[simp] theorem branch_zero (I : Instrument Ω d) (o : Ω) {r : ℕ} :
    I.branch o (0 : JointOperator d r) = 0 := by simp [Instrument.branch]

/-- Sample a finite classical value and run its conditional instrument. -/
def mix (μ : PMF Ω) (next : Ω → Instrument Ξ d) : Instrument Ξ d :=
  thenBranch (sample μ d) next

theorem mix_branch (μ : PMF Ω) (next : Ω → Instrument Ξ d) (z : Ξ) {r : ℕ}
    (ρ : JointOperator d r) : (mix μ next).branch z ρ = ∑ o, (μ o).toReal • (next o).branch z ρ := by
  simp only [mix, thenBranch_branch, sample_branch, branch_smul]

/-- Assign a deterministic outcome to a private channel. -/
def mark (z : Ξ) (I : Instrument Unit d) : Instrument Ξ d :=
  thenBranch I (fun _ => sample (PMF.pure z) d)

theorem mark_branch [DecidableEq Ξ] (z : Ξ) (I : Instrument Unit d) (b : Ξ) {r : ℕ} (ρ : JointOperator d r) :
    (mark z I).branch b ρ = if b = z then I.branch () ρ else 0 := by
  rw [mark, thenBranch_branch, Fintype.sum_unique, sample_branch]
  by_cases h : b = z <;> simp [PMF.pure_apply, h]

end
end OwfCommit.InstrumentComposition
