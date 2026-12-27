import OwfCommit.Circuits.Simulation.SimulatorViews

/-!
# Exact output channels for a change of basis indices

A bijection of indices is implemented by one permutation matrix. Both
the real and the simulated output are transformed by the same channel.
In particular the trace distance is preserved exactly.
-/
namespace OwfCommit.PrivateDimension
open Matrix OutputChannel
open CircuitSimulator (isometry isometry_apply isometry_distance)
open private OwfCommit.ProverResponseLaw.insert_isometry
  OwfCommit.ProverResponseLaw.insert_entry from OwfCommit.Arguments.Graph.ProverResponseLaw
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {n p : ℕ}

def indexChannel (e : Fin p ≃ Fin n) : Channel n p :=
  isometry (ProverResponseLaw.insert e.symm.toEmbedding)
    (OwfCommit.ProverResponseLaw.insert_isometry _)

theorem indexChannel_apply (e : Fin p ≃ Fin n) (σ : Operator n) :
    (indexChannel e).apply σ = σ.submatrix e e := by
  rw [indexChannel,isometry_apply]
  ext i j : 1
  obtain ⟨a,rfl⟩ := e.symm.surjective i
  obtain ⟨b,rfl⟩ := e.symm.surjective j
  rw [Matrix.submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact OwfCommit.ProverResponseLaw.insert_entry e.symm.toEmbedding σ a b

theorem indexChannel_inverse (e : Fin p ≃ Fin n) (σ : Operator n) :
    (indexChannel e.symm).apply ((indexChannel e).apply σ) = σ := by
  rw [indexChannel_apply,indexChannel_apply]
  ext i j : 1
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]

theorem indexChannel_distance (v : ReceiverViews) (e : Fin p ≃ Fin v.dim) :
    (Channel.mapViews v (indexChannel e)).traceDistance = v.traceDistance :=
  isometry_distance v _ (OwfCommit.ProverResponseLaw.insert_isometry _)

end
end OwfCommit.PrivateDimension
