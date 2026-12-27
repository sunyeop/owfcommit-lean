import OwfCommit.Extraction.SuccessBound.Mass

/-! Finite spectral resolution for a compressed projection. Keeping
the diagonal weights on the original memory avoids any purity assumption
on the input to either estimator call. -/
namespace OwfCommit.EstimateConcentrationSpectrum

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ}

/-- A positive resolution by eigenspaces of the effect. -/
structure Resolution (A : Operator d) where
  value : Fin d → ℝ
  axis : Fin d → Operator d
  pos : ∀ i, (axis i).PosSemidef
  complete : ∑ i, axis i = 1
  eigen : ∀ i, A * axis i = value i • axis i
  norm : ∀ i, (axis i).trace.re = 1

private theorem singleton_pos (i : Fin d) : (Matrix.single i i (1:ℂ)).PosSemidef := by
  simpa only [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,mul_one]
    using Matrix.posSemidef_conjTranspose_mul_self (Matrix.single i i (1:ℂ))

private theorem diag_axis (p : Fin d → ℝ) (i : Fin d) :
    Matrix.diagonal (Complex.ofReal ∘ p) * Matrix.single i i (1:ℂ) =
      p i • Matrix.single i i (1:ℂ) := by
  ext a b : 1
  by_cases h : i = a
  · subst a
    simp [Matrix.diagonal_mul,Complex.real_smul]
  · simp [Matrix.diagonal_mul,h]

def spectral (A : Operator d) (hA : A.IsHermitian) : Resolution A where
  value := hA.eigenvalues
  axis i := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.single i i 1)
  pos i := (singleton_pos i).mul_mul_conjTranspose_same _
  complete := by rw [← map_sum,Matrix.sum_single_one,map_one]
  eigen i := by
    let U := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    let y := Matrix.single i i (1:ℂ)
    have eq : A = U (Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
    change A * U y = hA.eigenvalues i • U y
    calc
      _ = U (Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues)) * U y :=
        congrArg (fun a => a * U y) eq
      _ = _ := by
        rw [← map_mul,diag_axis]
        simp only [y,U,Unitary.conjStarAlgAut_apply,Matrix.mul_smul,Matrix.smul_mul]
  norm i := by
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self]
    rw [Matrix.trace_mul_single]
    simp

theorem compress_pos (P : Projection e) (J : Matrix (Fin e) (Fin d) ℂ) :
    (Jᴴ * P.op * J).PosSemidef := by
  have pos : P.op.PosSemidef := by
    simpa only [P.adjoint,P.idem] using Matrix.posSemidef_conjTranspose_mul_self P.op
  exact pos.conjTranspose_mul_mul_same J

theorem compress_compl (P : Projection e) (J : Matrix (Fin e) (Fin d) ℂ) (iso : Jᴴ * J = 1) :
    (1 - Jᴴ * P.op * J).PosSemidef := by
  let Q : Projection e := ⟨P.outcome false, P.outcome_adjoint false,P.outcome_idem false⟩
  have h := compress_pos Q J
  change (Jᴴ * (1-P.op) * J).PosSemidef at h
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,iso] at h

variable {A : Operator d} (B : Resolution A)

theorem total_score (σ : Operator d) : ∑ i, score (B.axis i) σ = σ.trace.re := by
  rw [← score_sum,B.complete,score_one]

theorem value_nonneg (h : A.PosSemidef) (i : Fin d) : 0 ≤ B.value i := by
  have hp := score_pos h (B.pos i)
  rwa [score,B.eigen,trace_scale,B.norm,mul_one] at hp

theorem value_le (h : (1-A).PosSemidef) (i : Fin d) : B.value i ≤ 1 := by
  have hp := score_pos h (B.pos i)
  rwa [score,Matrix.sub_mul,Matrix.one_mul,B.eigen,Matrix.trace_sub,Complex.sub_re,
    trace_scale,B.norm,mul_one,sub_nonneg] at hp

def rawEffect (G : Dilation d) := G.initᴴ * G.accept * G.init

def physical (G : Dilation d) : Resolution (rawEffect G) :=
  spectral _ (compress_pos ⟨G.accept,G.hermitian,G.projective⟩ G.init).isHermitian

def bias (G : Dilation d) (i : Fin d) := 1/4 + (physical G).value i / 2

theorem bias_bounds (G : Dilation d) (i : Fin d) :
    1/4 ≤ bias G i ∧ bias G i ≤ 3/4 := by
  let P : Projection (d * G.workspace) := ⟨G.accept,G.hermitian,G.projective⟩
  have h := value_nonneg (physical G) (compress_pos P G.init) i
  have l := value_le (physical G) (compress_compl P G.init G.init_iso) i
  unfold bias
  constructor <;> linarith

def padded (G : Dilation d) : Resolution ((Layout.J G)ᴴ * Layout.P G * Layout.J G) where
  value := bias G
  axis := (physical G).axis
  pos := (physical G).pos
  complete := (physical G).complete
  norm := (physical G).norm
  eigen i := by
    rw [Layout.compression,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
    have eq := (physical G).eigen i
    unfold rawEffect at eq
    rw [eq]
    ext a b : 1
    simp only [bias, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring

end
end OwfCommit.EstimateConcentrationSpectrum
