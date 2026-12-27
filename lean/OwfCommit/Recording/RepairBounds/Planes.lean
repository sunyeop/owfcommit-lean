import OwfCommit.Recording.Concentration.Repeat
import OwfCommit.Recording.Estimates.UniformEstimateActiveCMSZ

/-! Two-projector repair at finite cutoff. The Gram identities include
both outcomes of the intervening observation. No diagonalization or
lower bound on a nonzero eigenvalue is used. -/
namespace OwfCommit.RepairBoundPlanes

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

theorem trace_gram (A σ : Operator d) :
    (push A σ).trace.re = score (Aᴴ*A) σ :=
  congrArg Complex.re (Matrix.trace_mul_cycle A σ Aᴴ)

theorem score_add (A B σ : Operator d) :
    score (A+B) σ = score A σ + score B σ := by
  simp [score,Matrix.add_mul]

theorem branch_push (P : Projection d) (b : Bool) (σ : Operator d) :
    P.branch b σ = push (P.outcome b) σ := by
  rw [push,P.outcome_adjoint]; rfl

theorem push_neg (A σ : Operator d) : push (-A) σ = push A σ := by simp [push]

variable (P Q : Projection d)

def C := Q.op * P.op
def H := P.op * C P Q
def M := 1 - H P Q
def R := C P Q - H P Q

theorem c_fix : Q.op * C P Q = C P Q := by rw [C,← Matrix.mul_assoc,Q.idem]
theorem h_fix : P.op * H P Q = H P Q := by rw [H,← Matrix.mul_assoc,P.idem]
theorem c_gram : (C P Q)ᴴ * C P Q = H P Q := by
  rw [show (C P Q)ᴴ = P.op * Q.op by rw [C,Matrix.conjTranspose_mul,P.adjoint,Q.adjoint],
    Matrix.mul_assoc,c_fix]; rfl

theorem h_adj : (H P Q)ᴴ = H P Q := by
  rw [← c_gram,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem m_adj : (M P Q)ᴴ = M P Q := by
  rw [M,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,h_adj]

theorem r_perp : P.op * R P Q = 0 := by
  rw [R,Matrix.mul_sub,h_fix,H,sub_self]

theorem r_obs : Q.op * R P Q = C P Q * M P Q := by
  have h : C P Q * H P Q = Q.op * H P Q := by
    rw [C,Matrix.mul_assoc,h_fix]
  rw [R,Matrix.mul_sub,c_fix,M,Matrix.mul_sub,Matrix.mul_one,h]

theorem r_gram : (R P Q)ᴴ * R P Q = H P Q * M P Q := by
  have hh : (H P Q)ᴴ * R P Q = 0 := by
    rw [H,Matrix.conjTranspose_mul,P.adjoint,Matrix.mul_assoc,r_perp,Matrix.mul_zero]
  have hc : (C P Q)ᴴ = P.op * Q.op := by rw [C,Matrix.conjTranspose_mul,P.adjoint,Q.adjoint]
  rw [show (R P Q)ᴴ = (C P Q)ᴴ - (H P Q)ᴴ by rw [R,Matrix.conjTranspose_sub],
    Matrix.sub_mul,hh,sub_zero,hc,Matrix.mul_assoc,r_obs,← Matrix.mul_assoc]; rfl

theorem recover : P.op * (Q.op * R P Q) = H P Q * M P Q := by
  rw [r_obs,← Matrix.mul_assoc]; rfl

theorem reverse : P.op * ((1-Q.op) * R P Q) = -(H P Q * M P Q) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,r_perp,recover,zero_sub]

theorem remain : (1-P.op) * (Q.op * R P Q) = R P Q * M P Q := by
  rw [Matrix.sub_mul,Matrix.one_mul,recover,r_obs,← Matrix.sub_mul]; rfl

theorem switch : (1-P.op) * ((1-Q.op) * R P Q) = R P Q * H P Q := by
  rw [Matrix.sub_mul 1 Q.op,Matrix.one_mul,Matrix.mul_sub,remain,Matrix.sub_mul,
    Matrix.one_mul,r_perp,sub_zero,M,Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel]

theorem mass_identity :
    (M P Q)ᴴ * M P Q + (H P Q)ᴴ * H P Q + (R P Q)ᴴ * R P Q + (R P Q)ᴴ * R P Q = 1 := by
  rw [m_adj,h_adj,r_gram,M]; noncomm_ring

theorem budget_identity :
    pullback (M P Q) (M P Q) + pullback (H P Q) (M P Q) +
      pullback (M P Q) (H P Q) + pullback (M P Q) (H P Q) = M P Q := by
  simp only [pullback,m_adj,h_adj]; unfold M; noncomm_ring

theorem decrease_identity :
    pullback (M P Q) ((R P Q)ᴴ * R P Q) + pullback (H P Q) ((R P Q)ᴴ * R P Q) +
      (H P Q * M P Q)ᴴ * (H P Q * M P Q) +
      (H P Q * M P Q)ᴴ * (H P Q * M P Q) = (R P Q)ᴴ * R P Q := by
  simp only [pullback,r_gram,Matrix.conjTranspose_mul,m_adj,h_adj]; unfold M; noncomm_ring

theorem budget_nonneg {σ : Operator d} (pos : σ.PosSemidef) : 0 ≤ score (M P Q) σ := by
  have eq : (M P Q)ᴴ * M P Q + (R P Q)ᴴ * R P Q = M P Q := by
    rw [m_adj,r_gram,M]; noncomm_ring
  have h := add_nonneg (trace_pos (push_pos (M P Q) pos)) (trace_pos (push_pos (R P Q) pos))
  rwa [trace_gram,trace_gram,← score_add,eq] at h

end
end OwfCommit.RepairBoundPlanes
