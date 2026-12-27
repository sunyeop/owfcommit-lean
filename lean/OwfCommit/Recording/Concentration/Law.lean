import OwfCommit.Recording.Concentration.Discard

/-! The second call starts from the posterior of the reported value.
Linearity recovers a joint fine-history sum without pretending that the
observer saw the private measurement history. -/
namespace OwfCommit.EstimateConcentrationLaw

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationCoin EstimateConcentrationDiscard HeavyInstalledEstimate
open SourceRootReadout SourceStopExecution RecorderMarginals
open private OwfCommit.SourceRootReadout.eventProb_bind from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.HeavySourceEstimate.FixedSeed.eventProb_map
  OwfCommit.HeavySourceEstimate.law_real from OwfCommit.Recording.HeavySources.SourceEstimate
open private OwfCommit.RetainedWorkspace.unitReference_inj from OwfCommit.Simulation.RetainedWorkspace
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem readout_op (I : Instrument X d) (f : X → Y) (ρ : Operator d) (y : Y) :
    branchOperator (readout I f) y ρ = ∑ x, if f x = y then branchOperator I x ρ else 0 := by
  apply OwfCommit.RetainedWorkspace.unitReference_inj
  rw [← unitReference_branch,readout_branch]
  simp only [unitReference_branch]
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [unitReference,Matrix.sum_apply,Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro x _
  split <;> rfl

theorem branch_scale (I : Instrument X d) (x : X) (c : ℝ) (ρ : Operator d) :
    branchOperator I x (c • ρ) = c • branchOperator I x ρ := by
  simp only [branchOperator,Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem branch_sum (I : Instrument X d) (x : X) (ρ : Y → Operator d) :
    branchOperator I x (∑ y, ρ y) = ∑ y, branchOperator I x (ρ y) := by
  simp only [branchOperator,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem branch_zero (I : Instrument X d) (x : X) : branchOperator I x 0 = 0 := by
  simp [branchOperator]

def joint (I : Instrument X d) (ρ : Operator d) (x y : X) : ℝ :=
  (branchOperator I y (branchOperator I x ρ)).trace.re

theorem joint_sum (I : Instrument X d) (ρ : State d) :
    ∑ x, ∑ y, joint I ρ.density x y = 1 := by
  have norm (σ : Operator d) : ∑ y, (branchOperator I y σ).trace.re = σ.trace.re := by
    simp only [branchOperator, Matrix.trace_sum,Complex.re_sum]
    exact instrument_mass I σ
  simp only [joint,norm,ρ.normalized,Complex.one_re]

theorem after_read (I : Instrument X d) (f : X → Y) (ρ : State d) (a : Y) (y : X) :
    (Quantum.law (readout I f) ρ a).toReal *
        (Quantum.law I (Quantum.posterior (readout I f) ρ a) y).toReal =
      ∑ x, if f x = a then joint I ρ.density x y else 0 := by
  have weighted : (Quantum.law (readout I f) ρ a).toReal •
      (Quantum.posterior (readout I f) ρ a).density =
      branchOperator (readout I f) a ρ.density := Quantum.posterior_weight _ _ _
  rw [OwfCommit.HeavySourceEstimate.law_real I,← trace_scale,← branch_scale,weighted,readout_op,
    branch_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  split
  · rfl
  · rw [branch_zero,Matrix.trace_zero,Complex.zero_re]

theorem repeat_event (I : Instrument X d) (f : X → Option (Fin l)) (ρ : State d)
    (test : Option (Fin l) × Option (Fin l) → Prop) :
    eventProb (repeatLaw (readout I f) ρ) test =
      ∑ x, ∑ y, if test (f x,f y) then joint I ρ.density x y else 0 := by
  rw [repeatLaw, OwfCommit.SourceRootReadout.eventProb_bind]
  have mapped (a : Option (Fin l)) (σ : State d) :
      eventProb ((Quantum.law (readout I f) σ).map (a, ·)) test =
        ∑ y, if test (a,f y) then (Quantum.law I σ y).toReal else 0 := by
    rw [HeavyWitnessInstrument.law_readout, PMF.map_comp,
      OwfCommit.HeavySourceEstimate.FixedSeed.eventProb_map]
    rfl
  simp only [mapped, Finset.mul_sum, mul_ite,mul_zero,after_read]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have row (a : Option (Fin l)) :
      (if test (a,f y) then ∑ x, @ite ℝ (f x = a) (Classical.propDecidable _) (joint I ρ.density x y) 0 else 0) =
        ∑ x, if f x = a then (if test (f x,f y) then joint I ρ.density x y else 0) else 0 := by
    by_cases good : test (a,f y)
    · rw [ite_eq_left good]
      apply Finset.sum_congr rfl
      intro x _
      split
      next e => rw [e,ite_eq_left good]
      next => rfl
    · rw [ite_eq_right good]
      symm
      apply Finset.sum_eq_zero
      intro x _
      split
      next e => rw [e,ite_eq_right good]
      next => rfl
  simp_rw [row]
  rw [Finset.sum_comm]
  simp

def report (t : ℕ) (h : Bits (2*(t+1))) : Option (Fin (2*(t+1)+1)) :=
  some ⟨repetitions _ true h,Nat.lt_succ_of_le (repetitions_le _ _ _)⟩

theorem raw_report (t : ℕ) (h : Bits (2*(t+1))) :
    rawValue t (report t h) = rate (2*(t+1)) true h := by
  simp only [rawValue,report,value,rate]
  ring

theorem physical_event (G : Dilation d) (t : ℕ) (ρ : State d) (ε : ℝ) :
    eventProb (repeatLaw (estimator G t) ρ)
      (fun a => ε < |rawValue t a.1 - rawValue t a.2|) =
      ∑ x, ∑ y, if ε < |rate (2*(t+1)) true x - rate (2*(t+1)) true y|
        then joint (measured G t) ρ.density x y else 0 := by
  have h := repeat_event (measured G t) (report t) ρ
    (fun a => ε < |rawValue t a.1 - rawValue t a.2|)
  simp only [raw_report] at h
  exact h

end
end OwfCommit.EstimateConcentrationLaw
