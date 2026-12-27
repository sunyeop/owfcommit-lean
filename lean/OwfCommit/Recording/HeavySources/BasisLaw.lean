import OwfCommit.Recording.Estimates.TrialDilation
import OwfCommit.Recording.RecorderLinearReplay

/-! Read the recorded finite Kraus labels with a basis measurement on
the initialized dilation. The blank label has zero probability. -/
namespace OwfCommit.HeavyBasisLaw

open ClassicalInteraction Matrix ProverInstruments SourceStopExecution
open InstrumentDilation TrialDilation
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.SourceStopExecution.Quantum.measure_trace from OwfCommit.Recording.SourceStopExecution

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (ρ : State d)

/-- Append the instrument's actual blank workspace to the input density. -/
def initialized : State (d * workspace J) :=
  (RecorderLinearReplay.embedMemory (init J) (RecorderLinearReplay.flag_isometry d (blank J))
    ⟨true,ρ⟩).state

theorem forward_density : (Quantum.rotate (forward J) (initialized J ρ)).density =
    embed J * ρ.density * (embed J)ᴴ := by
  change (forward J : Operator _) * (init J * ρ.density * (init J)ᴴ) *
    (forward J : Operator _)ᴴ = _
  rw [← forward_initialized J,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem diagonal_record (u : Fin d) (r : Record J) :
    (embed J * ρ.density * (embed J)ᴴ) (coordinate J (u,r)) (coordinate J (u,r)) =
      match r with
      | none => 0
      | some p => (J.kraus p.1 p.2 * ρ.density * (J.kraus p.1 p.2)ᴴ) u u := by
  cases r <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply]

private theorem read_trace (x : Option X) :
    (∑ j, if readLabel J j = x then ((Quantum.rotate (forward J) (initialized J ρ)).density j j).re else 0) =
      match x with
      | none => 0
      | some o => (∑ k, J.kraus o k * ρ.density * (J.kraus o k)ᴴ).trace.re := by
  rw [forward_density,← (coordinate J).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [diagonal_record,readLabel,Equiv.symm_apply_apply,Fintype.sum_option,Fintype.sum_sigma,
    Option.map_none,Option.map_some,Complex.zero_re,ite_self,zero_add]
  cases x with
  | none => simp
  | some x =>
    simp only [Option.some.injEq,Matrix.trace,Matrix.diag,Matrix.sum_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp

/-- The measured outcome of the initialized unitary dilation is exactly the
instrument's Born law, with the outcome wrapped in the recorded label. -/
theorem measure_forward :
    ((Quantum.basis (Quantum.rotate (forward J) (initialized J ρ))).map (readLabel J)) =
      (Quantum.law J ρ).map some := by
  ext x
  rw [← Quantum.measure_law,Quantum.law_apply,OwfCommit.SourceStopExecution.Quantum.measure_trace,read_trace,
    PMF.map_apply]
  cases x with
  | none => simp
  | some x =>
    rw [tsum_eq_single x,Quantum.law_apply]
    · simp
    · intro y h
      simp [Ne.symm h]

end
end OwfCommit.HeavyBasisLaw
