import OwfCommit.Circuits.PrivateRegisters.Output

/-!
# Restoring the data marginal and individual record weights

The reordering is independent of the record value. Its action on each
record block, including off-diagonal blocks, is the inverse of the
original change to the sample coordinates. Thus one may also discard the
record before moving the memory back.
-/

namespace OwfCommit.PrivateDimension
open ClassicalInteraction Matrix OutputChannel CompiledViews
open TranscriptBridge (attach sector sector_ext sector_attach forget forget_discard)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

variable {d m r : ℕ}

theorem output_sector_matrix (ρ : JointOperator (1*m) (d*r)) (a b : Fin m) :
    sector a b (back ρ) =
      (sector a b ρ).submatrix (sampleIndex d r) (sampleIndex d r) := by
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  exact output_sector ρ a b i j u v

theorem output_sector_trace (ρ : JointOperator (1*m) (d*r)) (a b : Fin m) :
    (sector a b (back ρ)).trace = (sector a b ρ).trace := by
  rw [output_sector_matrix]
  exact (sampleIndex d r).sum_comp (fun i => sector a b ρ i i)

theorem output_attach (a : Fin m) (σ : JointOperator d r) :
    back (attach a (front σ)) = attach a σ := by
  apply sector_ext
  intro b c
  rw [output_sector_matrix,sector_attach,sector_attach]
  split
  · ext i j : 1
    simp only [front,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  · rfl

theorem output_forget (ρ : JointOperator (1*m) (d*r)) :
    forget (back ρ) = (forget ρ).submatrix (sampleIndex d r) (sampleIndex d r) := by
  ext i j : 1
  simp only [forget,output_sector_matrix,Matrix.sum_apply,Matrix.submatrix_apply]

theorem output_forget_front (ρ : JointOperator (1*m) (d*r)) :
    front (forget (back ρ)) = forget ρ := by
  rw [output_forget]
  ext i j : 1
  simp only [front,Matrix.submatrix_apply,Equiv.apply_symm_apply]

def dataIndex (d r : ℕ) : Fin (d*r) ≃ Fin (1*(d*r)) :=
  finProdFinEquiv.symm.trans ((sampleIndex d r).trans finProdFinEquiv)

theorem reindex_data (ρ : JointOperator 1 (d*r)) :
    (indexChannel (dataIndex d r)).apply (jointToOperator ρ) =
      jointToOperator (ρ.submatrix (sampleIndex d r) (sampleIndex d r)) := by
  rw [indexChannel_apply]
  ext i j : 1
  simp only [jointToOperator,Matrix.submatrix_apply,dataIndex,Equiv.trans_apply,
    Equiv.symm_apply_apply]

theorem reindex_data_front (ρ : JointOperator d r) :
    (indexChannel (dataIndex d r)).apply (jointToOperator (front ρ)) =
      jointToOperator ρ := by
  rw [reindex_data]
  ext i j : 1
  simp only [jointToOperator,front,Matrix.submatrix_apply,Equiv.symm_apply_apply]

theorem reindex_discard_joint (ρ : JointOperator (1*m) (d*r)) :
    (withReference (discard d m) r).apply (jointToOperator (back ρ)) =
      (indexChannel (dataIndex d r)).apply
        ((withReference (discard 1 m) (d*r)).apply (jointToOperator ρ)) := by
  rw [← forget_discard,← forget_discard,output_forget,reindex_data]

theorem reindex_discard (σ : Operator ((1*m)*(d*r))) :
    (withReference (discard d m) r).apply ((reindexChannel d m r).apply σ) =
      (indexChannel (dataIndex d r)).apply ((withReference (discard 1 m) (d*r)).apply σ) := by
  let ρ : JointOperator (1*m) (d*r) := σ.submatrix finProdFinEquiv finProdFinEquiv
  have eq : jointToOperator ρ = σ := by
    ext i j : 1
    simp only [jointToOperator,ρ,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  rw [← eq,reindex_apply,reindex_discard_joint]

end
end OwfCommit.PrivateDimension
