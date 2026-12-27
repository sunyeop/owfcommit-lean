import OwfCommit.Recording.Concentration.Restore

/-! Discarding the padded flag and the blank workspace returns the
same system matrix on the initialized sector, in the physical basis.
The estimator uses the equally exact decoder which resets at cutoff. -/
namespace OwfCommit.EstimateConcentrationDiscard

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationSpectrum EstimateConcentrationCoin EstimateConcentrationPlanes EstimateConcentrationRestore
open SourceRootReadout
open private OwfCommit.NativeGuessRepair.flagVector OwfCommit.NativeGuessRepair.amplitude
  OwfCommit.NativeGuessRepair.amplitude_sq from OwfCommit.Binding.NativeGuessRepair
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (G : Dilation d)
local notation "amp" => OwfCommit.NativeGuessRepair.amplitude

theorem layout_slice (i : Fin d) (a : Fin 3) (b : Fin G.workspace) :
    Layout.layout d G.workspace (finProdFinEquiv (i, finProdFinEquiv (a,b))) =
      (a,finProdFinEquiv (i,b)) := by
  simp [Layout.layout]

theorem J_entry (i j : Fin d) (a : Fin 3) (b : Fin G.workspace) :
    Layout.J G (finProdFinEquiv (i,finProdFinEquiv (a,b))) j =
      if i = j ∧ b = G.blank then amp a else 0 := by
  rw [Layout.J,Matrix.submatrix_apply,layout_slice]
  simp [NativeGuessRepair.init, Layout.inputLayout, Dilation.init,
    InstrumentDilation.zeroEmbedding,OwfCommit.NativeGuessRepair.flagVector, mul_ite]

theorem J_apply (σ : Operator d) (i j : Fin d) (a : Fin 3) (b : Fin G.workspace) :
    (Layout.J G * σ) (finProdFinEquiv (i,finProdFinEquiv (a,b))) j =
      if b = G.blank then amp a * σ i j else 0 := by
  rw [Matrix.mul_apply]
  by_cases eq : b = G.blank
  · simp [J_entry,eq,ite_mul]
  · simp [J_entry,eq]

theorem loaded_slice (σ : Operator d) (i j : Fin d) (a : Fin 3) (b : Fin G.workspace) :
    (Layout.J G * σ * (Layout.J G)ᴴ) (finProdFinEquiv (i,finProdFinEquiv (a,b)))
        (finProdFinEquiv (j,finProdFinEquiv (a,b))) =
      if b = G.blank then star (amp a) * amp a * σ i j else 0 := by
  rw [Matrix.mul_apply]
  by_cases eq : b = G.blank
  · simp [J_apply,J_entry,eq,Matrix.conjTranspose_apply,apply_ite (starRingEnd ℂ),mul_ite]
    ring
  · simp [J_apply,eq]

theorem discard_return (σ : Operator d) :
    (OutputChannel.discard d (3*G.workspace)).apply (load (physicalFrame G) true σ) = σ := by
  change (OutputChannel.discard d (3*G.workspace)).apply
    (Layout.J G * σ * (Layout.J G)ᴴ) = _
  ext i j : 1
  rw [OutputChannel.discard_apply_entry,← (finProdFinEquiv :
    Fin 3 × Fin G.workspace ≃ Fin (3*G.workspace)).sum_comp,Fintype.sum_prod_type]
  simp only [loaded_slice,Finset.sum_ite_eq', Finset.mem_univ,↓reduceIte,
    OwfCommit.NativeGuessRepair.amplitude_sq, Fin.sum_univ_three]
  norm_num
  ring

def measured (t : ℕ) := fine (physicalFrame G) (StateRecoveryChannel.channel (Layout.J G) (Layout.J_iso G)) t

theorem measured_trace (t : ℕ) (h : Bits (2*(t+1))) (σ : Operator d) :
    (branchOperator (measured G t) h σ).trace.re =
      ∑ i, weight (bias G i) (2*(t+1)) true h * score ((physical G).axis i) σ :=
  fine_trace (physicalFrame G) (padded G) _ t h σ

theorem measured_lower (t : ℕ) (h : Bits (2*(t+1))) (i : Fin d)
    {σ : Operator d} (pos : σ.PosSemidef) :
    (1-(5/8:ℝ)^(t+1)) * (weight (bias G i) (2*(t+1)) true h * score ((physical G).axis i) σ) ≤
      score ((physical G).axis i) (branchOperator (measured G t) h σ) :=
  fine_lower (physicalFrame G) (padded G) _
    (StateRecoveryChannel.on_input (Layout.J G) (Layout.J_iso G)) (bias_bounds G) t h i pos

end
end OwfCommit.EstimateConcentrationDiscard
