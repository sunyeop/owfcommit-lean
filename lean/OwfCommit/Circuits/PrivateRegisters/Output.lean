import OwfCommit.Circuits.PrivateRegisters.OutputBase
import OwfCommit.Circuits.PrivateRegisters.BypassBase
import OwfCommit.Transcripts.Encoding.Channel

/-!
# Restoring idle private memory in a joint transcript view

The simulator outputs only the record beside a one-dimensional data
register. The idle private memory occupies the first factor of the
enlarged reference. Reorganize these coordinates for the comparison
with the original experiment. The permutation neither measures nor
discards the private or the reference register.
-/
namespace OwfCommit.PrivateDimension
open ClassicalInteraction Matrix OutputChannel CompiledViews
open TranscriptBridge (attach sector sector_entry sector_ext sector_sum sector_attach ClassicalLog)
open TranscriptBuffer (relabel relabel_apply)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
set_option maxRecDepth 3000

variable {d m r k : ℕ}

/-- The coordinate of the old experiment for each flattened output index. -/
def flatIndex (d m r : ℕ) : Fin ((d*m)*r) ≃ Fin ((1*m)*(d*r)) :=
  finProdFinEquiv.symm.trans ((backIndex d m r).trans finProdFinEquiv)

def reindexChannel (d m r : ℕ) : Channel ((1*m)*(d*r)) ((d*m)*r) :=
  indexChannel (flatIndex d m r)

theorem reindex_apply (ρ : JointOperator (1*m) (d*r)) :
    (reindexChannel d m r).apply (jointToOperator ρ) = jointToOperator (back ρ) := by
  rw [reindexChannel,indexChannel_apply]
  ext i j : 1
  simp only [jointToOperator,Matrix.submatrix_apply,flatIndex,Equiv.trans_apply,
    Equiv.symm_apply_apply,back]

theorem reindex_inverse (σ : Operator ((1*m)*(d*r))) :
    (indexChannel (flatIndex d m r).symm).apply ((reindexChannel d m r).apply σ) = σ :=
  indexChannel_inverse _ _

/-- Only the private data coordinates move. This identity holds for
off-diagonal label pairs and all reference entries as well. -/
theorem output_sector (ρ : JointOperator (1*m) (d*r)) (a b : Fin m)
    (i j : Fin d) (u v : Fin r) :
    sector a b (back ρ) (i,u) (j,v) =
      sector a b ρ (0,finProdFinEquiv (i,u)) (0,finProdFinEquiv (j,v)) := by
  rw [sector_entry,sector_entry,back_entry]

theorem output_sector_zero (ρ : JointOperator (1*m) (d*r)) (a b : Fin m) :
    sector a b (back ρ) = 0 ↔ sector a b ρ = 0 := by
  constructor
  · intro h
    ext x y : 1
    obtain ⟨p,x⟩ := x
    obtain ⟨q,y⟩ := y
    obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective y
    rw [Subsingleton.elim p (0 : Fin 1),Subsingleton.elim q (0 : Fin 1),
      ← output_sector,h]
    rfl
  · intro h
    ext x y : 1
    obtain ⟨i,u⟩ := x
    obtain ⟨j,v⟩ := y
    rw [output_sector,h]
    rfl

theorem output_classical (ρ : JointOperator (1*m) (d*r)) :
    ClassicalLog (back ρ) ↔ ClassicalLog ρ :=
  ⟨fun h a b ne => (output_sector_zero ρ a b).mp (h a b ne),
   fun h a b ne => (output_sector_zero ρ a b).mpr (h a b ne)⟩

/-- The same label function is applied to both experiments, even when
several old labels have the same image. -/
theorem output_replay (g : Fin m → Fin k) (ρ : JointOperator (1*m) (d*r)) :
    (∑ a, attach (g a) (sector a a (back ρ))) =
      back (∑ a, attach (g a) (sector a a ρ)) := by
  apply sector_ext
  intro a b
  ext x y : 1
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  rw [output_sector,sector_sum,sector_sum,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [sector_attach,sector_attach]
  split
  · exact output_sector ρ c c i j u v
  · rfl

theorem reindex_relabel_joint (g : Fin m → Fin k) (ρ : JointOperator (1*m) (d*r)) :
    (withReference (relabel d g) r).apply (jointToOperator (back ρ)) =
      (reindexChannel d k r).apply
        ((withReference (relabel 1 g) (d*r)).apply (jointToOperator ρ)) := by
  rw [relabel_apply,relabel_apply,reindex_apply,output_replay]

theorem reindex_relabel (g : Fin m → Fin k) (σ : Operator ((1*m)*(d*r))) :
    (withReference (relabel d g) r).apply ((reindexChannel d m r).apply σ) =
      (reindexChannel d k r).apply ((withReference (relabel 1 g) (d*r)).apply σ) := by
  let ρ : JointOperator (1*m) (d*r) := σ.submatrix finProdFinEquiv finProdFinEquiv
  have eq : jointToOperator ρ = σ := by
    ext i j : 1
    simp only [jointToOperator,ρ,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  rw [← eq,reindex_apply,reindex_relabel_joint]

/-- A view may store its dimension as a field. Its equality to the
input dimension suffices without definitional reduction of the view. -/
def output (d m r : ℕ) (v : ReceiverViews) (fit : v.dim = (1*m)*(d*r)) : ReceiverViews :=
  Channel.mapViews v (indexChannel ((flatIndex d m r).trans (finCongr fit.symm)))

variable (d m r : ℕ) (v : ReceiverViews) (fit : v.dim = (1*m)*(d*r))

theorem output_apply (b : Bool) :
    (output d m r v fit).state b = (reindexChannel d m r).apply
      ((v.state b).submatrix (Fin.cast fit.symm) (Fin.cast fit.symm)) := by
  unfold output Channel.mapViews reindexChannel
  dsimp only
  rw [indexChannel_apply,indexChannel_apply]
  rfl

theorem output_state (b : Bool) (ρ : JointOperator (1*m) (d*r))
    (h : (v.state b).submatrix (Fin.cast fit.symm) (Fin.cast fit.symm) = jointToOperator ρ) :
    (output d m r v fit).state b = jointToOperator (back ρ) := by
  rw [output_apply,h,reindex_apply]

theorem output_distance :
    (output d m r v fit).traceDistance = v.traceDistance :=
  indexChannel_distance _ _

theorem output_distance_le :
    (output d m r v fit).traceDistance ≤ v.traceDistance :=
  Channel.traceDistance_mapViews_le _ _

theorem output_relabel (g : Fin m → Fin k) (b : Bool) :
    (withReference (relabel d g) r).apply ((output d m r v fit).state b) =
      (reindexChannel d k r).apply ((withReference (relabel 1 g) (d*r)).apply
        ((v.state b).submatrix (Fin.cast fit.symm) (Fin.cast fit.symm))) := by
  rw [output_apply,reindex_relabel]

end
end OwfCommit.PrivateDimension
