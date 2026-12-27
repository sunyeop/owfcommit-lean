import OwfCommit.Simulation.Implementation.PhaseLayout

/-!
# The blank input of the padded simulation circuit

Padding sends the blank record of the instrument dilation to the all-zero binary workspace
and preserves the private input.
-/
namespace OwfCommit.SZKForwardZero

open ClassicalInteraction Matrix SZKPhaseLayout
open scoped Classical
noncomputable section

/-- The old blank column is injected at the all-zero word of the binary workspace. -/
theorem padding_zeroInput {d : ℕ} (I : Instrument Bool d) :
    padding I * InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I) =
      (padded I).zeroInput := by
  ext row j : 1
  rw [Matrix.mul_apply]
  let column := InstrumentDilation.coordinate I (j,none)
  change (∑ c, padding I row c * (if c = column then (1 : ℂ) else 0)) = _
  rw [Finset.sum_eq_single column]
  · obtain ⟨⟨a,x⟩,rfl⟩ := (coordinate d (width I)).surjective row
    rw [zeroInput_coordinate]
    simp only [eq_self, ite_true, mul_one, padding, column, recordInjection_coordinate,
      label_blank, (coordinate d (width I)).injective.eq_iff, Prod.mk.injEq]
  · intro c _ h
    simp [h]
  · simp

end
end OwfCommit.SZKForwardZero
