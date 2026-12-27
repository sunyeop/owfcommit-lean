import OwfCommit.Recording.RepairBounds.Gentle

/-! Selected labels in the physical register. Tracing the workspace
retains exactly the corresponding Kraus branches, with no conditioning
on the hidden Kraus index. -/
namespace OwfCommit.RepairBoundSelection

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open RepairBoundPlanes RepairBoundGentle UniformEstimateRepair CMSZCompletion
open PublicRepairSchedule (η δ)
open EstimateConcentrationRestore (score_sum_state)
open InstrumentDilation
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.TrialDilation.projected_coordinate from OwfCommit.Recording.Estimates.TrialDilation
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {X : Type} [Fintype X] (I : Instrument X d)

abbrev space := d * workspace I
abbrev forget := OutputChannel.discard d (workspace I)
def load (σ : Operator d) := sandwich (embed I) σ

theorem load_pos {σ : Operator d} (pos : σ.PosSemidef) :
    (load I σ).PosSemidef := pos.mul_mul_conjTranspose_same _

theorem load_trace (σ : Operator d) : (load I σ).trace = σ.trace := by
  rw [load,sandwich,Matrix.trace_mul_cycle,embed_isometry,Matrix.one_mul]

theorem slice (pick : X → Bool) (o : InstrumentDilation.Record I) :
    (forget I).kraus (index I o) * ((labelTest I pick).op * embed I) =
      match o with
      | none => 0
      | some ⟨x,k⟩ => if pick x then I.kraus x k else 0 := by
  ext i j : 1
  rw [OwfCommit.InstrumentDilation.discard_slice]
  change (TrialDilation.projector I pick * embed I) (coordinate I (i,o)) j = _
  rw [OwfCommit.TrialDilation.projected_coordinate,embed_coordinate]
  rcases o with _ | ⟨x,k⟩
  · simp
  · cases hx : pick x <;> simp [hx]

theorem select (pick : X → Bool) (σ : Operator d) :
    (forget I).apply (push (labelTest I pick).op (load I σ)) =
      ∑ x, if pick x then branchOperator I x σ else 0 := by
  let K := (labelTest I pick).op * embed I
  have h (j : Fin (workspace I)) :
      (forget I).kraus j * push (labelTest I pick).op (load I σ) * ((forget I).kraus j)ᴴ =
        push ((forget I).kraus j * K) σ := by
    simp only [K,push,load,sandwich,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change (∑ j : Fin (workspace I), (forget I).kraus j * push (labelTest I pick).op (load I σ) *
    ((forget I).kraus j)ᴴ) = _
  rw [← (index I).sum_comp,Fintype.sum_option,Fintype.sum_sigma]
  simp only [h,K,slice]
  have hz : push 0 σ = 0 := by simp [push]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro x _
  cases pick x
  · simp [hz]
  · simp only [ite_true]; rfl

theorem leave_mass (pick : X → Bool) (σ : Operator d) :
    (push ((labelTest I pick).outcome false) (load I σ)).trace.re =
      ∑ x, if pick x then 0 else (branchOperator I x σ).trace.re := by
  have mass := branch_mass (labelTest I pick).instrument (load I σ)
  rw [Fintype.sum_bool,Projection.instrument_branch,Projection.instrument_branch,
    branch_push,branch_push,load_trace] at mass
  have eq := congrArg (fun A => A.trace.re) (select I pick σ)
  simp only [OutputChannel.Channel.trace_apply, Matrix.trace_sum,Complex.re_sum] at eq
  change (push (labelTest I pick).op (load I σ)).trace.re + _ = _ at mass
  rw [eq,← branch_mass I σ] at mass
  apply add_left_cancel (a := ∑ x, (if pick x then branchOperator I x σ else (0 : Operator d)).trace.re)
  rw [mass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases pick x <;> simp

end
end OwfCommit.RepairBoundSelection
