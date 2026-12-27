import OwfCommit.Circuits.PrivateRegisters.BypassBase

/-!
# Bypassing the private register in a label-producing channel

Tensor a one-dimensional input channel with the identity on the memory.
Two changes of coordinates expose the original memory as the private input
and place the produced label after the memory on output. The Kraus index
is unchanged, and the construction is independent of the reference.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction RelationExecution Matrix OutputChannel
open CompiledViews (withReference)
open scoped Kronecker
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {d e m r : ℕ}

private def addUnit (d : ℕ) : Fin d ≃ Fin (1*d) where
  toFun i := finProdFinEquiv (0,i)
  invFun p := (finProdFinEquiv.symm p).2
  left_inv i := by simp only [Equiv.symm_apply_apply]
  right_inv p := by
    have z : (finProdFinEquiv.symm p).1 = 0 := Subsingleton.elim _ _
    simp only [← z,Prod.mk.eta,Equiv.apply_symm_apply]

private def putAfter (d m : ℕ) : Fin (d*m) ≃ Fin ((1*m)*d) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin d) (Fin m)).trans
    ((Equiv.prodCongr (addUnit m) (Equiv.refl (Fin d))).trans finProdFinEquiv))

private theorem putAfter_apply (i : Fin d) (k : Fin m) :
    putAfter d m (finProdFinEquiv (i,k)) = finProdFinEquiv (finProdFinEquiv (0,k),i) := by
  rw [putAfter,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private theorem transport_complete {p t : ℕ} (C : Channel d e)
    (f : Fin p ≃ Fin e) (g : Fin t ≃ Fin d) :
    (∑ j, ((C.kraus j).submatrix f g)ᴴ * (C.kraus j).submatrix f g) = 1 := by
  simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  calc
    _ = (∑ j, (C.kraus j)ᴴ * C.kraus j).submatrix g g := by
      ext i k : 1
      simp only [Matrix.submatrix_apply,Matrix.sum_apply]
    _ = 1 := by rw [C.complete,Matrix.submatrix_one_equiv]

def bypass (d : ℕ) (C : Channel 1 (1*m)) : Channel d (d*m) where
  rank := C.rank
  kraus j := ((withReference C d).kraus j).submatrix (putAfter d m) (addUnit d)
  complete := transport_complete (withReference C d) (putAfter d m) (addUnit d)

theorem bypass_rank (d : ℕ) (C : Channel 1 (1*m)) : (bypass d C).rank = C.rank := rfl

theorem reference_kraus (C : Channel d e) (k : Fin C.rank)
    (i : Fin e) (j : Fin d) (a b : Fin r) :
    (withReference C r).kraus k (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) =
      C.kraus k i j * (1 : Operator r) a b := by
  change ((C.kraus k ⊗ₖ (1 : Operator r)).submatrix finProdFinEquiv.symm
    finProdFinEquiv.symm) (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) = _
  rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem bypass_kraus (C : Channel 1 (1*m)) (z : Fin C.rank)
    (i j : Fin d) (k : Fin m) :
    (bypass d C).kraus z (finProdFinEquiv (i,k)) j =
      C.kraus z (finProdFinEquiv (0,k)) 0 * (1 : Operator d) i j := by
  change (withReference C d).kraus z (putAfter d m (finProdFinEquiv (i,k)))
    (finProdFinEquiv (0,j)) = _
  rw [putAfter_apply,reference_kraus]

end
end OwfCommit.PrivateDimension
