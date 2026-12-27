import OwfCommit.Circuits.PrivateRegisters.BypassChannel
import OwfCommit.Circuits.PrivateRegisters.Output

/-!
# Exact simulation with a bypassed memory

The same private channel works at every reference dimension. The proof
identifies each extended Kraus matrix before summing the channel, so
neither positivity nor normalization of the joint input is required.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction RelationExecution Matrix OutputChannel
open CompiledViews (withReference)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 2700

variable {d m r : ℕ}

def flatSampleIndex (d r : ℕ) : Fin (d*r) ≃ Fin (1*(d*r)) :=
  finProdFinEquiv.symm.trans ((sampleIndex d r).trans finProdFinEquiv)

theorem flatSampleIndex_apply (i : Fin d) (a : Fin r) :
    flatSampleIndex d r (finProdFinEquiv (i,a)) =
      finProdFinEquiv (0,finProdFinEquiv (i,a)) := by
  rw [flatSampleIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem flatIndex_apply (i : Fin d) (k : Fin m) (a : Fin r) :
    flatIndex d m r (finProdFinEquiv (finProdFinEquiv (i,k),a)) =
      finProdFinEquiv (finProdFinEquiv (0,k),finProdFinEquiv (i,a)) := by
  rw [flatIndex,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,backIndex_apply]

theorem flat_front (ρ : JointOperator d r) :
    (jointToOperator (front ρ)).submatrix (flatSampleIndex d r) (flatSampleIndex d r) =
      jointToOperator ρ := by
  ext i j : 1
  simp only [jointToOperator,front,Matrix.submatrix_apply,flatSampleIndex,Equiv.trans_apply,
    Equiv.symm_apply_apply]

theorem bypass_reference_kraus (d r : ℕ) (C : Channel 1 (1*m)) (z : Fin C.rank) :
    (withReference (bypass d C) r).kraus z =
      ((withReference C (d*r)).kraus z).submatrix (flatIndex d m r) (flatSampleIndex d r) := by
  ext x y : 1
  obtain ⟨⟨p,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [reference_kraus,bypass_kraus,Matrix.submatrix_apply,flatIndex_apply,
    flatSampleIndex_apply,reference_kraus]
  by_cases hi : i = j <;> by_cases ha : a = b <;>
    simp [Matrix.one_apply,finProdFinEquiv.injective.eq_iff,hi,ha]

theorem bypass_apply (d : ℕ) (C : Channel 1 (1*m)) (ρ : JointOperator d r) :
    (withReference (bypass d C) r).apply (jointToOperator ρ) =
      ((withReference C (d*r)).apply (jointToOperator (front ρ))).submatrix
        (flatIndex d m r) (flatIndex d m r) := by
  rw [Channel.apply,Channel.apply,← flat_front ρ]
  ext i j : 1
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [bypass_reference_kraus,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_apply]

theorem bypass_reindex (d : ℕ) (C : Channel 1 (1*m)) (ρ : JointOperator d r) :
    (withReference (bypass d C) r).apply (jointToOperator ρ) =
      (reindexChannel d m r).apply
        ((withReference C (d*r)).apply (jointToOperator (front ρ))) := by
  rw [bypass_apply,reindexChannel,indexChannel_apply]

theorem bypass_back (d : ℕ) (C : Channel 1 (1*m)) (ρ : JointOperator d r)
    (σ : JointOperator (1*m) (d*r))
    (h : (withReference C (d*r)).apply (jointToOperator (front ρ)) = jointToOperator σ) :
    (withReference (bypass d C) r).apply (jointToOperator ρ) =
      jointToOperator (back σ) := by
  rw [bypass_reindex,h,reindex_apply]

theorem bypass_sample {R} (X : TrueSample R) (C : Channel 1 (1*m)) :
    (withReference (bypass X.privateDim C) X.referenceDim).apply (jointToOperator X.initial) =
      (reindexChannel X.privateDim m X.referenceDim).apply
        ((withReference C (sample X).referenceDim).apply (jointToOperator (sample X).initial)) :=
  bypass_reindex X.privateDim C X.initial

end
end OwfCommit.PrivateDimension
