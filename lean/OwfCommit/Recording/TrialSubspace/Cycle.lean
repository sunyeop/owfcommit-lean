import OwfCommit.Recording.TrialSubspace.Surround

/-! Read the coarse label, run its conditional channel, and erase the
active slot. Either the channel result or the original label is exposed. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d D k t u s : ℕ} {X Y Z O : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

def cycle (M : Run Z D k t) (R : Z → Run Y D k u)
    (reset : Run Unit D k s) (combine : Z → Y → O) : Run O D k (t+(u+s)) :=
  seq M fun z => seq (R z) fun y => changeLabel reset fun _ => combine z y

variable (J : Instrument X d) (read : Fin (localDim J) → Z)
  (e : Fin d ↪ Fin D) (a : Fin (localDim J) ↪ Fin D)
  (M : Run Z D k t) (R : Z → Run Y D k u) (reset : Run Unit D k s)
  (I : Z → Instrument Y (localDim J))
  (hblank : ∀ i, a (blank J i) = e i)
  (hM : Exact a M.plan t (GroupedRepair.measure (forward J) read))
  (hR : ∀ z, Exact a (R z).plan u (I z)) (hr : Resets e a reset)
include hblank hM hR hr

theorem cycle_pull (combine : Z → Y → O) (E : O → Operator D) :
    (eval (cycle M R reset combine).plan (t+(u+s)) [] E).submatrix e e =
      compress J (∑ z, ∑ y, ∑ j,
        let K : Operator (localDim J) := (I z).kraus y j *
          GroupedRepair.projector (forward J) read z
        Kᴴ * extend (InstrumentDilation.workspace J) ((E (combine z y)).submatrix e e) * K) := by
  have useBlank (L : Operator D) :
      L.submatrix e e = compress J (L.submatrix a a) := by
    ext i j : 1
    simp only [compress, Matrix.submatrix_apply, hblank]
  rw [useBlank]
  unfold cycle
  rw [eval_seq, hM]
  apply congrArg (compress J)
  unfold Resets at hr
  unfold Exact at hR
  simp only [eval_seq, hR, eval_changeLabel, hr, Function.comp_apply, ipull,
    GroupedRepair.measure, Fintype.sum_unique, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit hR in
theorem cycle_exact (R : Z → Run Bool D k u) (I : Z → Instrument Bool (localDim J))
    (hI : ∀ z, Exact a (R z).plan u (I z)) :
    LocalExact J read I e (cycle M R reset (fun _ y => y)).plan (t+(u+s)) :=
  cycle_pull J read e a M R reset I hblank hM hI hr (fun _ y => y)

omit hR in
theorem record_exact (R : Z → Run Unit D k u) (I : Z → Instrument Unit (localDim J))
    (hI : ∀ z, Exact a (R z).plan u (I z)) :
    RecordExact J read I e (cycle M R reset (fun z _ => z)).plan (t+(u+s)) := by
  intro E
  rw [cycle_pull J read e a M R reset I hblank hM hI hr]
  simp only [Fintype.sum_unique]
  rfl

end
end OwfCommit.TrialSubspace
