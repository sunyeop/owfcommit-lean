import OwfCommit.Recording.RepairBounds.Planes

/-! Finite stopping estimate for the repair loop. The remaining
mass decreases. Paying for it from the trace at each step gives an
inverse linear bound, uniformly over both projections. -/
namespace OwfCommit.RepairBoundCutoff

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open RepairBoundPlanes UniformEstimateRepair
open PublicRepairSchedule (η δ)
open private OwfCommit.CMSZCompletion.op_thenBranch OwfCommit.CMSZCompletion.op_idle
  from OwfCommit.Recording.Estimates.CMSZCompletion
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (P Q : Projection d)

def left (σ : Operator d) := push (M P Q) σ
def right (σ : Operator d) := push (H P Q) σ

def tail : ℕ → Operator d → ℝ
  | 0, σ => (push (R P Q) σ).trace.re
  | n+1, σ => tail n (left P Q σ) + tail n (right P Q σ)

theorem tail_zero (σ : Operator d) :
    tail P Q 0 σ = score ((R P Q)ᴴ * R P Q) σ := trace_gram _ _

theorem mass (σ : Operator d) :
    (left P Q σ).trace.re + (right P Q σ).trace.re + tail P Q 0 σ + tail P Q 0 σ =
      σ.trace.re := by
  simp only [left,right,tail_zero,trace_gram,← score_add,mass_identity,score_one]

theorem budget (σ : Operator d) :
    score (M P Q) (left P Q σ) + score (M P Q) (right P Q σ) +
    score (H P Q) (left P Q σ) + score (H P Q) (left P Q σ) = score (M P Q) σ := by
  simp only [left,right,← score_pb,← score_add,budget_identity]

theorem tail_pos (n : ℕ) {σ : Operator d} (pos : σ.PosSemidef) : 0 ≤ tail P Q n σ := by
  induction n generalizing σ with
  | zero => exact trace_pos (push_pos (R P Q) pos)
  | succ n ih =>
    rw [tail]
    exact add_nonneg (ih (push_pos _ pos)) (ih (push_pos _ pos))

theorem decreasing (n : ℕ) {σ : Operator d} (pos : σ.PosSemidef) :
    tail P Q (n+1) σ ≤ tail P Q n σ := by
  induction n generalizing σ with
  | zero =>
    have h := congrArg (fun A => score A σ) (decrease_identity P Q)
    simp only [score_add,score_pb,← trace_gram] at h
    rw [tail]
    simp only [tail,left,right]
    linarith only [h,trace_pos (push_pos (H P Q * M P Q) pos)]
  | succ n ih =>
    conv_lhs => rw [tail]
    conv_rhs => rw [tail]
    exact add_le_add (ih (push_pos _ pos)) (ih (push_pos _ pos))

theorem tail_le_initial (n : ℕ) {σ : Operator d} (pos : σ.PosSemidef) :
    tail P Q n σ ≤ tail P Q 0 σ :=
  (show Antitone (fun j => tail P Q j σ) from
    antitone_nat_of_succ_le (fun j => decreasing P Q j pos)) (Nat.zero_le n)

theorem tail_pay (n : ℕ) {σ : Operator d} (pos : σ.PosSemidef) :
    ((n : ℝ)+1)*tail P Q n σ ≤ σ.trace.re := by
  induction n generalizing σ with
  | zero =>
    have hL : 0 ≤ (left P Q σ).trace.re := trace_pos (push_pos _ pos)
    have hR : 0 ≤ (right P Q σ).trace.re := trace_pos (push_pos _ pos)
    simp only [Nat.cast_zero,zero_add,one_mul]
    linarith only [hL,hR,mass P Q σ,tail_pos P Q 0 pos]
  | succ n ih =>
    have h := add_le_add (ih (σ := left P Q σ) (push_pos _ pos))
      (ih (σ := right P Q σ) (push_pos _ pos))
    rw [← mul_add,← tail] at h
    rw [Nat.cast_succ]
    linarith only [h,tail_le_initial P Q (n+1) pos,tail_pos P Q 0 pos,mass P Q σ]

theorem tail_bound {n : ℕ} (hn : 0 < n) {σ : Operator d} (pos : σ.PosSemidef) :
    tail P Q n σ ≤ η n * σ.trace.re := by
  unfold η
  rw [le_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  linarith only [tail_pay P Q n pos,tail_pos P Q n pos]

end
end OwfCommit.RepairBoundCutoff
