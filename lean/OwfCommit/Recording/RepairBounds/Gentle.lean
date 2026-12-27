import OwfCommit.Recording.RepairBounds.Loop

/-! A linear comparison for an arbitrary positive effect bounded by
the trace. Completing a square before averaging avoids conditioning on
a particular estimate or a particular damage outcome. -/
namespace OwfCommit.RepairBoundGentle

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open RepairBoundPlanes UniformEstimateRepair
open PublicRepairSchedule (η δ)
open private OwfCommit.CMSZCompletion.op_thenBranch OwfCommit.CMSZCompletion.op_idle
  from OwfCommit.Recording.Estimates.CMSZCompletion
open RepairBoundLoop
open EstimateConcentrationRestore (score_sum_state)
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {X : Type} [Fintype X]

def Test (V : Operator d) : Prop :=
  ∀ σ : Operator d, σ.PosSemidef → 0 ≤ score V σ ∧ score V σ ≤ σ.trace.re

theorem sub_state (V σ τ : Operator d) :
    score V (σ-τ) = score V σ - score V τ := by simp [score,Matrix.mul_sub]

theorem complete_square (P : Projection d) (σ : Operator d) (a : ℝ) :
    push (1 - a • P.outcome false) σ =
      σ - a • (σ - push P.op σ) + (a^2 - a) • push (P.outcome false) σ := by
  simp only [Projection.outcome,Bool.false_eq_true,↓reduceIte,push,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,star_trivial,P.adjoint,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem gentle (P : Projection d) {n : ℕ} (hn : 0 < n)
    {V : Operator d} (test : Test V) {σ : Operator d} (pos : σ.PosSemidef) :
    score V σ ≤ score V (push P.op σ) + η n * σ.trace.re +
      (n:ℝ)*(push (P.outcome false) σ).trace.re := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have h := (test _ (push_pos (1 - (n:ℝ) • P.outcome false) pos)).1
  rw [complete_square,add_state,sub_state,score_scale,sub_state,score_scale] at h
  have t := test _ (push_pos (P.outcome false) pos)
  have loss := mul_le_mul_of_nonneg_left t.2 (sq_nonneg (n:ℝ))
  apply (mul_le_mul_iff_right₀ a).mp
  rw [mul_add,mul_add,← mul_assoc (n:ℝ) (η n),η,mul_inv_cancel₀ a.ne',one_mul]
  linarith only [h,loss,(test _ pos).2,mul_nonneg a.le t.1]

def before (I : Instrument X d) (x : X) (V : Operator d) : Operator d :=
  ∑ k, pullback (I.kraus x k) V

theorem before_score (I : Instrument X d) (x : X) (V σ : Operator d) :
    score (before I x V) σ = score V (branchOperator I x σ) := by
  simp only [before,score_sum,score_pb,branchOperator,score_sum_state]; rfl

theorem branch_psd (I : Instrument X d) (x : X) {σ : Operator d} (pos : σ.PosSemidef) :
    (branchOperator I x σ).PosSemidef :=
  Matrix.posSemidef_sum _ (fun k _ => pos.mul_mul_conjTranspose_same (I.kraus x k))

theorem branch_mass (I : Instrument X d) (σ : Operator d) :
    ∑ x, (branchOperator I x σ).trace.re = σ.trace.re := by
  simp only [branchOperator, Matrix.trace_sum,Complex.re_sum]
  exact instrument_mass I σ

def total (P : Projection d) (Q : X → Projection d) (n : ℕ) (V : Operator d) :=
  ∑ x, pullback (Q x).op (before (restoreWork P (Q x) n) () V)

theorem total_score (P : Projection d) (Q : X → Projection d) (n : ℕ) (V σ : Operator d) :
    score (total P Q n V) σ =
      ∑ x, score V (branchOperator (restoreWork P (Q x) n) () (push (Q x).op σ)) := by
  simp only [total,score_sum,score_pb,before_score]

theorem total_test (P : Projection d) (Q : X → Projection d) (n : ℕ)
    {V : Operator d} (test : Test V)
    (sub : ∀ σ : Operator d, σ.PosSemidef →
      ∑ x, (push (Q x).op σ).trace.re ≤ σ.trace.re) :
    Test (total P Q n V) := by
  intro σ pos
  rw [total_score]
  constructor
  · exact Finset.sum_nonneg fun x _ => (test _ (branch_psd _ _ (push_pos _ pos))).1
  · refine le_trans (Finset.sum_le_sum ?_) (sub _ pos)
    intro x _
    have eq := branch_mass (restoreWork P (Q x) n) (push (Q x).op σ)
    rw [Fintype.sum_unique] at eq
    exact (test _ (branch_psd _ _ (push_pos _ pos))).2.trans_eq eq

theorem total_bound (P : Projection d) (Q : X → Projection d) {n : ℕ} (hn : 0 < n)
    {V : Operator d} (test : Test V)
    (sub : ∀ σ : Operator d, σ.PosSemidef →
      ∑ x, (push (Q x).op σ).trace.re ≤ σ.trace.re)
    (near : ∀ x (σ : Operator d), σ.PosSemidef →
      score V (push P.op (push (Q x).op σ)) ≤ δ n * (push (Q x).op σ).trace.re)
    {σ : Operator d} (pos : σ.PosSemidef) :
    score (total P Q n V) σ ≤
      Fintype.card X * ((δ n + η n)*σ.trace.re) + η n * σ.trace.re +
        (n:ℝ)*(push (P.outcome false) σ).trace.re := by
  refine (gentle P hn (total_test P Q n test sub) pos).trans
    (add_le_add_left (add_le_add_left ?_ _) _)
  rw [total_score]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      restore_bound P (Q x) V (fun τ p => (test τ p).2) (near x) (sq_nonneg _) hn pos))

end
end OwfCommit.RepairBoundGentle
