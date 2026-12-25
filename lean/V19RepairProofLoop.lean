import V19RepairProofCutoff

/-! The actual early-stop instrument spends the potential only on
successful branches. At cutoff the entire remaining state is charged. -/
namespace OwfCommit.V19RepairProofLoop

open Matrix ClassicalInteraction InteractiveHashing V19CHVSetupBound
open ProverInstruments V19HeavySourceEstimate V19BoundProofMass V19CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open V19RepairProofPlanes V19UniformEstimateRepair
open V19PublicRepairSchedule (η δ)
open private OwfCommit.V19CMSZCompletion.op_thenBranch OwfCommit.V19CMSZCompletion.op_idle
  from V19CMSZCompletion
open V19RepairProofCutoff
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (P Q : Projection d)

theorem add_state (V σ τ : Operator d) :
    score V (σ+τ) = score V σ + score V τ := by simp [score,Matrix.mul_add]

def loop (n : ℕ) (σ : Operator d) : Operator d :=
  branchOperator (cleanup Q P n false) () (push (R P Q) σ)

theorem live_step (n : ℕ) (σ : Operator d) :
    branchOperator (cleanup Q P n true) () σ = σ := by
  cases n <;> exact OwfCommit.V19CMSZCompletion.op_idle _

theorem next (n : ℕ) (σ : Operator d) :
    loop P Q (n+1) σ =
      (push (H P Q) (left P Q σ) + loop P Q n (left P Q σ)) +
      (push (H P Q) (left P Q σ) + loop P Q n (right P Q σ)) := by
  unfold loop
  rw [cleanup,OwfCommit.V19CMSZCompletion.op_thenBranch]
  simp only [OwfCommit.V19CMSZCompletion.op_thenBranch,Projection.instrument_branch,
    Fintype.sum_bool,live_step,branch_push,Projection.outcome,↓reduceIte,Bool.false_eq_true]
  simp only [left,right,← push_mul,recover,remain,reverse,switch,push_neg]

theorem first (n : ℕ) (σ : Operator d) :
    branchOperator (restoreWork P Q n) () (push Q.op (push P.op σ)) =
      push (H P Q) σ + loop P Q n σ := by
  rw [restoreWork,OwfCommit.V19CMSZCompletion.op_thenBranch,Fintype.sum_bool,live_step]
  simp only [Projection.instrument_branch,branch_push,Projection.outcome,↓reduceIte,
    Bool.false_eq_true,← push_mul,Matrix.sub_mul,Matrix.one_mul]
  rfl

variable (V : Operator d) (bound : ∀ σ : Operator d, σ.PosSemidef → score V σ ≤ σ.trace.re)
  {ε : ℝ} (near : ∀ σ : Operator d, σ.PosSemidef →
    score V (push P.op (push Q.op σ)) ≤ ε * (push Q.op σ).trace.re)

include near in
theorem success {σ : Operator d} (pos : σ.PosSemidef) :
    score V (push (H P Q) σ) ≤ ε * score (H P Q) σ := by
  have h := near _ (push_pos P.op pos)
  rw [← push_mul Q.op,← push_mul P.op,trace_gram,← C,c_gram] at h
  exact h

include near bound in
theorem loop_bound (nn : 0 ≤ ε) (n : ℕ) {σ : Operator d} (pos : σ.PosSemidef) :
    score V (loop P Q n σ) ≤ ε * score (M P Q) σ + tail P Q n σ := by
  induction n generalizing σ with
  | zero =>
    rw [loop,cleanup,OwfCommit.V19CMSZCompletion.op_idle,tail]
    exact le_add_of_nonneg_of_le (mul_nonneg nn (budget_nonneg P Q pos))
      (bound _ (push_pos _ pos))
  | succ n ih =>
    have lpos : (left P Q σ).PosSemidef := push_pos _ pos
    have rpos : (right P Q σ).PosSemidef := push_pos _ pos
    rw [next,tail,← budget P Q σ]
    simp only [add_state]
    linarith only [ih lpos,ih rpos,success P Q V near lpos]

include near bound in
theorem restore_bound (nn : 0 ≤ ε) {n : ℕ} (hn : 0 < n) {σ : Operator d} (pos : σ.PosSemidef) :
    score V (branchOperator (restoreWork P Q n) () (push Q.op (push P.op σ))) ≤
      (ε + η n)*σ.trace.re := by
  have hsum : score (H P Q) σ + score (M P Q) σ = σ.trace.re := by
    rw [← score_add,M,add_sub_cancel,score_one]
  rw [first,add_state]
  linarith only [success P Q V near pos,loop_bound P Q V bound near nn n pos,
    tail_bound P Q hn pos,congrArg (ε * ·) hsum]

end
end OwfCommit.V19RepairProofLoop
