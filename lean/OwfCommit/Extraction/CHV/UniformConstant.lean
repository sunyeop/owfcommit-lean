import OwfCommit.Hashing.UniformTargetTheorem

/-! A single positive constant in the ideal extraction bound suffices for
all adversaries and all circuit widths. In particular the width of the
inverter may itself be chosen after this constant is fixed. -/
namespace OwfCommit.CHVUniformConstant
open ClassicalInteraction PublicHashKey OperationalPooledCHV NativeSenderOpening NativeCHVCompiler
open scoped Classical
noncomputable section
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (cfg : CHVDiscreteCut.Parameters)

private def scale (n a : ℕ) (d : ℕ → ℕ) : ℝ :=
  (inversePower n a / 2)^2 / ((2 : ℝ)^(ThresholdParameters.output n 0) * (TreeSourceExtraction.labelWidth n (d n) : ℝ)^2)

/-- Uniform numerical assertion on the public experiments, before any
choice of interpreter, attacker, reflection, or inverter width. -/
def PublicBound (δ : ℝ) : Prop :=
  ∀ {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
    (X : Native I f n h sign k b) (a : ℕ) c j,
    inversePower n a / 2 < CHVUniformTarget.honest X c j (PMF.pure (0 : Fin 1)) →
    δ * scale n a d ≤ CHVPhysicalTarget.uniformPhysicalProbability X c j (PMF.pure (0 : Fin 1)) cfg a

open private OwfCommit.PaperInterpreter.Native from OwfCommit.Extraction.CHV.PaperInterpreter
open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint

/-- One reciprocal integral constant works simultaneously at the paper
entry points, even for preparations whose width depends on that constant. -/
theorem commonConstant {δ : ℝ} (positive : 0 < δ) (lower : PublicBound (I := I) (f := f) cfg δ) :
    ∃ C : ℕ+, ∀ (J : Interpreter) (u : J.Program) (sign : Bool) (k a : ℕ)
      (reflection : Reflection (I := I) (f := f) J u),
      CHVPhysicalTarget.Estimate J u sign k a C reflection cfg := by
  obtain ⟨N, large⟩ := exists_nat_gt (1 / δ)
  have posN : 0 < N := by
    have posR : (0 : ℝ) < N := lt_trans (one_div_pos.mpr positive) large
    exact_mod_cast posR
  let C : ℕ+ := ⟨N,posN⟩
  have posC : 0 < (C : ℝ) := by exact_mod_cast posN
  have unit : (1 : ℝ) ≤ (C : ℝ) * δ := ((div_lt_iff₀ positive).mp large).le
  have reciprocal : (C : ℝ)⁻¹ ≤ δ := by
    rw [← one_div,div_le_iff₀ posC,mul_comm]
    exact unit
  refine ⟨C,?_⟩
  intro J u sign k a reflection n h c j
  dsimp only
  intro honest
  let X := OwfCommit.PaperInterpreter.Native J u sign k a C reflection n h
  have base := lower X a c j honest
  have nn : 0 ≤ scale n a d := by unfold scale; positivity
  have le := mul_le_mul_of_nonneg_right reciprocal nn
  refine le_trans ?_ base
  trans (C : ℝ)⁻¹ * scale n a d
  · apply le_of_eq
    unfold scale OwfCommit.FixedCHVEndpoint.extractionDenominator
    rw [div_eq_mul_inv,div_eq_mul_inv]
    simp only [mul_inv_rev]
    ring_nf
  · exact le

end
end OwfCommit.CHVUniformConstant
