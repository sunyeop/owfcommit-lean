import OwfCommit.Circuits.PrivateRegisters.Bypass
import OwfCommit.Quantum.KrausEquality

/-!
# The bypass channel leaves the entire input state unchanged

The produced label system factors from the original joint input. This
holds even when the label output has off-diagonal coherences. Discarding
that system therefore restores all input correlations exactly.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction Matrix OutputChannel
open CompiledViews (withReference)
open TranscriptBridge (sector forget forget_discard)
open scoped Kronecker
open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {d m r : ℕ}

theorem front_tensor (ρ : JointOperator d r) :
    front ρ = (1 : Operator 1) ⊗ₖ jointToOperator ρ := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  have e : i = j := Subsingleton.elim _ _
  change jointToOperator ρ a b = (1 : Operator 1) i j * jointToOperator ρ a b
  rw [e,Matrix.one_apply_eq,one_mul]

theorem bypass_tensor (C : Channel 1 (1*m)) (ρ : JointOperator d r) :
    (withReference (bypass d C) r).apply (jointToOperator ρ) =
      jointToOperator (back (C.apply 1 ⊗ₖ jointToOperator ρ)) := by
  apply bypass_back
  rw [front_tensor]
  refine (KrausEquality.flattenedAction_joint C.kraus
    ((1 : Operator 1) ⊗ₖ jointToOperator ρ)).trans ?_
  apply congrArg jointToOperator
  exact OwfCommit.KrausEquality.action_tensor C.kraus 1 (jointToOperator ρ)

theorem sector_back_tensor (L : Operator (1*m)) (ρ : JointOperator d r) (k l : Fin m) :
    sector k l (back (L ⊗ₖ jointToOperator ρ)) =
      L (finProdFinEquiv (0,k)) (finProdFinEquiv (0,l)) • ρ := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [output_sector,TranscriptBridge.sector_entry,Matrix.smul_apply]
  simp only [Matrix.kroneckerMap_apply,jointToOperator,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,smul_eq_mul]

theorem forget_back_tensor (L : Operator (1*m)) (ρ : JointOperator d r) :
    forget (back (L ⊗ₖ jointToOperator ρ)) = L.trace • ρ := by
  have h : (∑ k : Fin m, L (finProdFinEquiv (0,k)) (finProdFinEquiv (0,k))) =
      L.trace := by
    change _ = ∑ x, L x x
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
    exact (Fintype.sum_unique (fun x : Fin 1 => ∑ y : Fin m,
      L (finProdFinEquiv (x,y)) (finProdFinEquiv (x,y)))).symm
  simp only [forget,sector_back_tensor,← Finset.sum_smul,h]

theorem bypass_discard (C : Channel 1 (1*m)) (ρ : JointOperator d r) :
    (withReference (discard d m) r).apply
      ((withReference (bypass d C) r).apply (jointToOperator ρ)) =
        jointToOperator ρ := by
  rw [bypass_tensor,← forget_discard,forget_back_tensor,C.trace_apply]
  have t : (1 : Operator 1).trace = 1 := by simp
  rw [t,one_smul]

theorem bypass_discard_operator (d r : ℕ) (C : Channel 1 (1*m)) (σ : Operator (d*r)) :
    (withReference (discard d m) r).apply ((withReference (bypass d C) r).apply σ) = σ := by
  let ρ : JointOperator d r := σ.submatrix finProdFinEquiv finProdFinEquiv
  have e : jointToOperator ρ = σ := by
    ext i j : 1
    simp only [jointToOperator,ρ,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  rw [← e,bypass_discard]

end
end OwfCommit.PrivateDimension
