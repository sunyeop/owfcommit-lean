import OwfCommit.Recording.Concentration.Spectrum
import OwfCommit.Extraction.CHV.Blockwise
import OwfCommit.Circuits.RowSynthesis.Probe

/-! Transfer eigencolumn identities to Löwner bounds. All bounds act
on the whole input operator, independently of the number of eigenvalues. -/
namespace OwfCommit.RowSynthesisSpectral

open Matrix ClassicalInteraction EstimateConcentrationSpectrum ExtractionBoundMass
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 600000

variable {d : ℕ} {A : Operator d} {x : ℝ}

theorem sqrt_eigen (hA : A.PosSemidef) (hx : 0 ≤ x) (Y : Operator d)
    (hy : A * Y = x • Y) :
    CFC.sqrt A * Y = Real.sqrt x • Y := by
  have h := CHVBlockwise.sqrt_intertwine hA
    ((Matrix.PosSemidef.one : (1:Operator d).PosSemidef).smul hx)
    (E := Y) (by rw [Matrix.mul_smul, Matrix.mul_one,hy])
  have sq : CFC.sqrt (x • (1:Operator d)) = Real.sqrt x • (1:Operator d) := by
    refine (CFC.sqrt_eq_iff _ _
      ((Matrix.PosSemidef.one : (1:Operator d).PosSemidef).smul hx).nonneg
      ((Matrix.PosSemidef.one : (1:Operator d).PosSemidef).smul (Real.sqrt_nonneg x)).nonneg).mpr ?_
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,Real.mul_self_sqrt hx]
  rw [h,sq,Matrix.mul_smul,Matrix.mul_one]

theorem inv_eigen (hA : IsUnit A) (hx : 0 < x) (Y : Operator d)
    (hy : A * Y = x • Y) :
    A⁻¹ * Y = x⁻¹ • Y := by
  calc
    _ = A⁻¹ * (x⁻¹ • (x • Y)) := by rw [inv_smul_smul₀ hx.ne']
    _ = _ := by
      rw [Matrix.mul_smul,← hy,← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),Matrix.one_mul]

variable (R : Resolution A)

theorem bound_below {lo : ℝ} (h : (A - lo • (1:Operator d)).PosSemidef)
    (i : Fin d) : lo ≤ R.value i := by
  have p := score_pos h (R.pos i)
  rwa [score,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,R.eigen,Matrix.trace_sub,
    Complex.sub_re,trace_scale,trace_scale,R.norm,mul_one,mul_one,sub_nonneg] at p

theorem expand_axis (B : Operator d) :
    ∑ i, B * R.axis i = B := by rw [← Matrix.mul_sum,R.complete,Matrix.mul_one]

theorem real_axis (B : Operator d) (v : Fin d → ℝ)
    (eig : ∀ i, B * R.axis i = v i • R.axis i) : Bᴴ = B := by
  have ex : B = ∑ i, v i • R.axis i := by
    rw [← expand_axis R B]
    exact Finset.sum_congr rfl fun i _ => eig i
  rw [ex,Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_smul,star_trivial,(R.pos i).isHermitian]

theorem axis_bound (B : Operator d) (ε : ℝ)
    (eig : ∀ i, ∃ v : ℝ, B * R.axis i = v • R.axis i ∧ v ≤ ε) :
    B ≤ ε • (1:Operator d) := by
  rw [← expand_axis R B, ← R.complete]
  rw [Finset.smul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨v,hv,hle⟩ := eig i
  rw [hv]
  exact Matrix.le_iff.mpr (by
    rw [← sub_smul]
    exact (R.pos i).smul (sub_nonneg.mpr hle))

theorem axis_square_bound (B : Operator d) (ε : ℝ)
    (eig : ∀ i, ∃ v : ℝ, B * R.axis i = v • R.axis i ∧ v^2 ≤ ε) :
    Bᴴ * B ≤ ε • (1:Operator d) := by
  choose v hv le using eig
  rw [real_axis R B v hv]
  apply axis_bound R
  intro i
  exact ⟨(v i)^2,by rw [Matrix.mul_assoc,hv,Matrix.mul_smul,hv,smul_smul,pow_two],le i⟩

theorem norm_of_gram {H : Type} [Fintype H] {X : Matrix H (Fin d) ℂ} {ε : ℝ}
    (nonneg : 0 ≤ ε) (bound : Xᴴ * X ≤ ε • (1:Operator d)) : ‖X‖^2 ≤ ε := by
  rw [pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self]
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ nonneg (Matrix.posSemidef_conjTranspose_mul_self X).nonneg,
    Algebra.algebraMap_eq_smul_one]
  exact bound

end
end OwfCommit.RowSynthesisSpectral
