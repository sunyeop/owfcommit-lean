import OwfCommit.Extraction.SuccessBound.Games

/-!
# Branch norms in the extraction bound

Two factorizations of each compatible row give a triangle bound from the terms with zero, one
or two records. A squared Euclidean norm represents the total accepted mass for mixed inputs
and positive final effects.
-/
namespace OwfCommit.ExtractionBoundNorms

open ExtractionBoundScale ExtractionBoundIdentity
noncomputable section

/-- Equations (22)–(25) imply the triangle estimate, using the two
compatible factorizations at every step. The normal term is bounded by
the same coefficient as the one-record terms. -/
theorem triangle_of_branch_norms {R H : Type*} [Ring R] [SeminormedAddCommGroup H]
    {q t r : ℕ} {h : ℝ} {p : Fin (r+1) → ℝ}
    (T : R →+ H) (L U V Eu Ev : ℕ → R)
    (hu : ∀ i < r, L i = U i * (1 - Eu i))
    (hv : ∀ j < r, L j = V j * (1 - Ev j))
    (realRun : ‖T (segment L 0 r)‖^2 = (zeta q ^ r)^2 * h)
    (normalRun : ‖T (segment V 0 r)‖^2 ≤ (2:ℝ)^q * p 0)
    (oneRecord : ∀ j : Fin r, ‖T (segment V j.val r * Ev j.val * segment U 0 j.val)‖^2 ≤
      (2:ℝ)^(q+1) * p j.succ)
    (twoRecords : ∀ j < r, ∀ i < j,
      ‖T (segment V j r * Ev j * segment U i j * Eu i * segment L 0 i)‖^2 ≤
        4 * (zeta q ^ i)^2 * (1 / (2:ℝ)^t)) :
    Triangle q t h p := by
  have hz : 0 ≤ zeta q := Real.sqrt_nonneg _
  have hreal := congrArg Real.sqrt realRun
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hz r)] at hreal
  have hnorm := Real.sqrt_le_sqrt normalRun
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hnorm
  have h0 : ‖T (segment V 0 r)‖ ≤ Real.sqrt (2 * (2:ℝ)^q) * Real.sqrt (p 0) := by
    refine hnorm.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    linarith [show 0 < (2:ℝ)^q by positivity]
  have hone (j : Fin r) :
      ‖T (segment V j.val r * Ev j.val * segment U 0 j.val)‖ ≤
        Real.sqrt (2 * (2:ℝ)^q) * Real.sqrt (p j.succ) := by
    have hj := Real.sqrt_le_sqrt (oneRecord j)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), pow_succ, mul_comm ((2:ℝ)^q)] at hj
    exact hj
  have htwo (j : ℕ) (hj : j < r) (i : ℕ) (hi : i < j) :
      ‖T (segment V j r * Ev j * segment U i j * Eu i * segment L 0 i)‖ ≤
        2 * Real.sqrt (1 / (2:ℝ)^t) * zeta q ^ i := by
    have hji := Real.sqrt_le_sqrt (twoRecords j hj i hi)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (pow_nonneg hz i), show Real.sqrt 4 = 2 by norm_num] at hji
    exact hji.trans_eq (by ring)
  unfold Triangle
  rw [← hreal,Fin.sum_univ_succ,mul_add]
  refine (norm_decomposition T L U V Eu Ev r hu hv).trans (add_le_add (add_le_add h0 ?_) ?_)
  · rw [← Fin.sum_univ_eq_sum_range (fun j => ‖T (segment V j r * Ev j * segment U 0 j)‖),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hone j
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => htwo j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)

open ClassicalInteraction CHVSetupBound CHVIdealStrategy
open private OwfCommit.CHVIdealStrategy.count from OwfCommit.Extraction.CHV.IdealStrategy
set_option backward.isDefEq.respectTransparency false

/-- The common sender's actual zero-coin branch factors using precisely
the recorded Kraus matrix of the same sender. This supplies the two
pointwise factorizations whenever both endpoint labels are compatible. -/
theorem row_factor {d w : ℕ} (S : Sender d) {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/2)
    (H : Transcript) (pos : ℕ) (y : Bits (w+1)) (row : Bits w) (b : Bool)
    (compatible : b = want y row) :
    Real.sqrt (2 * ((1-η) / (Fintype.card (Bits w) : ℝ))) •
      (S.read H b * S.gate H (InteractiveHashing.encodeRow pos row)) =
    S.rewind η hp hu H pos y row false * (1 - Real.sqrt 2 • S.record η hp hu H pos (some y)) := by
  subst b
  let P := S.rows (w := w) H pos
  have h := rewind_factor P η hp hu y row (want y row) (0 : Fin 1) (by rfl)
  have hrec : S.record η hp hu H pos (some y) = recordSuccess (bias P y) (1-2*η) := rfl
  rw [hrec, recordSuccess, smul_inv_smul₀ (by positivity : (Real.sqrt 2) ≠ 0), sub_sub_cancel,
    ← doubledGram P η y]
  unfold Sender.rewind
  erw [Bool.xor_false]
  exact h

open Matrix
open scoped MatrixOrder ComplexOrder

variable {Ω : Type} [Fintype Ω] {d : ℕ}

/-- One Hilbert space for all accepted branches, including mixed
initial states and nonprojective final effects. -/
def observe (E : Ω → Operator d) (ρ : Operator d) :
    (Ω → Operator d) →+ EuclideanSpace ℂ (Ω × Fin d × Fin d) where
  toFun A := WithLp.toLp 2 fun ω =>
    (CFC.sqrt (E ω.1) * A ω.1 * CFC.sqrt ρ) ω.2.1 ω.2.2
  map_zero' := by ext; simp
  map_add' A B := by ext; simp [Matrix.mul_add, Matrix.add_mul]

private theorem squareTrace (M : Operator d) :
    (∑ i, ∑ j, ‖M i j‖^2) = (M * Mᴴ).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem observe_squared (E : Ω → Operator d) (ρ : Operator d)
    (hE : ∀ ω, (E ω).PosSemidef) (hρ : ρ.PosSemidef) (A : Ω → Operator d) :
    ‖observe E ρ A‖^2 = ∑ ω, (E ω * (A ω * ρ * (A ω)ᴴ)).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, ‖(CFC.sqrt (E ω) * A ω * CFC.sqrt ρ) i j‖^2) = _
  rw [squareTrace,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  have hρsqrt : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (CFC.sqrt_nonneg _).posSemidef.1
  have hesqrt : (CFC.sqrt (E ω))ᴴ = CFC.sqrt (E ω) := (CFC.sqrt_nonneg _).posSemidef.1
  simp only [hρsqrt,hesqrt,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (CFC.sqrt ρ) (CFC.sqrt ρ),
    CFC.sqrt_mul_sqrt_self _ hρ.nonneg, Matrix.trace_mul_comm _ (CFC.sqrt (E ω))]
  simp only [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ (hE ω).nonneg]

end
end OwfCommit.ExtractionBoundNorms
