import OwfCommit.Recording.Concentration.History
import OwfCommit.Recording.Estimates.CMSZCompletion

/-! Lower bounds on the weight restored to each spectral sector.
The state at cutoff may be arbitrary. Its contribution remains positive
and is never assumed to be in the initialized subspace. -/
namespace OwfCommit.EstimateConcentrationRestore

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationSpectrum EstimateConcentrationCoin EstimateConcentrationPlanes EstimateConcentrationTransition
open EstimateConcentrationHistory SourceRootReadout SourceStopExecution InstrumentComposition
open private OwfCommit.CMSZCompletion.op_thenBranch OwfCommit.CMSZCompletion.op_idle
  from OwfCommit.Recording.Estimates.CMSZCompletion
open private OwfCommit.RecorderInstrument.keepLabel OwfCommit.RecorderInstrument.keepLabel_at
  from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.RetainedWorkspace.unitReference_inj from OwfCommit.Simulation.RetainedWorkspace
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ} (F : Frame d e) (B : Resolution (effect F))

def retained (fuel : ℕ) (b : Bool) : ℝ := if b then 1 else 1-(5/8:ℝ)^fuel

theorem retained_step {p : ℝ} (range : 1/4 ≤ p ∧ p ≤ 3/4) (fuel : ℕ) :
    retained (fuel+1) false ≤
      ∑ y : Bool, ∑ c : Bool, retained fuel c * (step p false y * step p y c) := by
  simp only [Fintype.sum_bool,retained,step,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,pow_succ]
  have h := mul_nonneg (show 0 ≤ (5/8:ℝ)^fuel by positivity)
    (mul_nonneg (sub_nonneg.mpr range.1) (sub_nonneg.mpr range.2))
  linarith

theorem retained_le (fuel : ℕ) (b : Bool) : retained fuel false ≤ retained fuel b := by
  cases b
  · exact le_rfl
  · change 1 - (5/8:ℝ)^fuel ≤ 1
    exact sub_le_self _ (by positivity)

variable (D : OutputChannel.Channel e d) (restore : ∀ σ, D.apply (load F true σ) = σ)
  (range : ∀ i, 1/4 ≤ B.value i ∧ B.value i ≤ 3/4)

theorem score_sum_state {Ω : Type} [Fintype Ω] (E : Operator d) (σ : Ω → Operator d) :
    score E (∑ x, σ x) = ∑ x, score E (σ x) := by
  simp only [score,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

theorem discard_sum {Ω : Type} [Fintype Ω] (σ : Ω → Operator e) :
    D.apply (∑ x, σ x) = ∑ x, D.apply (σ x) := by
  simp only [OutputChannel.Channel.apply,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem clean_live (fuel : ℕ) (σ : Operator e) :
    branchOperator (cleanup F.P F.Q fuel true) () σ = σ := by
  cases fuel <;> exact OwfCommit.CMSZCompletion.op_idle _

theorem clean_next (fuel : ℕ) (σ : Operator d) :
    branchOperator (cleanup F.P F.Q (fuel+1) false) () (load F false σ) =
      ∑ y, ∑ c, branchOperator (cleanup F.P F.Q fuel c) ()
        (load F c (push (transfer F false y c) σ)) := by
  rw [cleanup,OwfCommit.CMSZCompletion.op_thenBranch]
  simp only [OwfCommit.CMSZCompletion.op_thenBranch,Projection.instrument_branch,pair_load]

include restore range in
theorem clean_lower (fuel : ℕ) (i : Fin d) (b : Bool) {σ : Operator d} (pos : σ.PosSemidef) :
    retained fuel b * amount F B i b σ ≤
      score (B.axis i) (D.apply (branchOperator (cleanup F.P F.Q fuel b) () (load F b σ))) := by
  induction fuel generalizing b σ with
  | zero =>
    cases b
    · rw [cleanup,OwfCommit.CMSZCompletion.op_idle]
      simp only [retained,Bool.false_eq_true,↓reduceIte,pow_zero,sub_self,zero_mul]
      exact score_pos (B.pos i) (D.apply_pos (load_pos F false pos))
    · rw [clean_live,restore]
      simp [amount,EstimateConcentrationTransition.gram,retained]
  | succ fuel ih =>
    cases b
    · rw [clean_next]
      simp only [discard_sum,score_sum_state]
      refine le_trans (mul_le_mul_of_nonneg_right (retained_step (range i) fuel)
        (amount_nonneg F B i false pos)) ?_
      simp only [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro c _
      rw [mul_assoc,← pair_amount]
      exact ih c (push_pos _ pos)
    · rw [clean_live,restore]
      simp [amount,EstimateConcentrationTransition.gram,retained]

theorem work_load (t : ℕ) (h : Bits (2*(t+1))) (σ : Operator d) :
    branchOperator (workEstimator F.P F.Q t) h (F.J * σ * F.Jᴴ) =
      branchOperator (cleanup F.P F.Q (t+1) (last true h)) ()
        (load F (last true h) (after F (t+1) true h σ)) := by
  have eq : branchOperator (workEstimator F.P F.Q t) h (F.J * σ * F.Jᴴ) =
      branchOperator (cleanup F.P F.Q (t+1) (last true h)) ()
        (branchOperator (alternation (2*(t+1)) F.P F.Q) h (F.J * σ * F.Jᴴ)) := by
    have hk := OwfCommit.RecorderInstrument.keepLabel_at (alternation (2*(t+1)) F.P F.Q)
      (fun h => cleanup F.P F.Q (t+1) (h ⟨2*(t+1)-1,by omega⟩)) h (unitReference (F.J * σ * F.Jᴴ))
    simp only [unitReference_branch] at hk
    rw [last, dite_eq_left (show 0 < 2*(t+1) by positivity)]
    exact OwfCommit.RetainedWorkspace.unitReference_inj hk
  rw [eq,alternation_history]
  exact congrArg (branchOperator (cleanup F.P F.Q (t+1) (last true h)) ())
    (history_load F (t+1) true h σ)

def fine (t : ℕ) := surround D F.J F.iso (workEstimator F.P F.Q t)

theorem fine_trace (t : ℕ) (h : Bits (2*(t+1))) (σ : Operator d) :
    (branchOperator (fine F D t) h σ).trace.re =
      ∑ i, weight (B.value i) (2*(t+1)) true h * score (B.axis i) σ := by
  rw [fine,surround_branch,OutputChannel.Channel.trace_apply,workEstimator_trace]
  exact history_score F B (t+1) h σ

include restore range in
theorem fine_lower (t : ℕ) (h : Bits (2*(t+1))) (i : Fin d)
    {σ : Operator d} (pos : σ.PosSemidef) :
    (1-(5/8:ℝ)^(t+1)) * (weight (B.value i) (2*(t+1)) true h * score (B.axis i) σ) ≤
      score (B.axis i) (branchOperator (fine F D t) h σ) := by
  rw [fine,surround_branch,work_load]
  have hp := after_pos F (t+1) true h pos
  refine le_trans ?_ (clean_lower F B D restore range _ i _ hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (retained_le _ _) (amount_nonneg F B i _ hp))
  rw [after_amount]
  simp only [retained,amount,EstimateConcentrationTransition.gram,Bool.false_eq_true,↓reduceIte,one_mul,
    le_refl]

end
end OwfCommit.EstimateConcentrationRestore
