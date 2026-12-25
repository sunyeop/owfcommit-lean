import V19EmitProofPorts
import V19EmitProofRead
import V19EmitProofWord

/-! A physical memory port for any encoding of the workspace tags.
The success equation works by restricting the initialized columns and
selecting the asserted final tag. -/
namespace OwfCommit.V19EmitProofRegister

open Matrix SimulatorCost ClassicalInteraction V19HeavyParentInstrument
open V19EmitProofWord V19EmitProofRead V19EmitProofPorts V19DecodeProofWalk
open V19CHVFullSpaceNode V19CoherentProofPad
open ProverResponseLaw (insert)
open private OwfCommit.V19CHVQueryExecution.includeBasis from V19CHVQueryExecution
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {w d p e : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
   (size : 2^p = d) (mark : Workspace P → Bits e)
local notation "D" => V19CHVFullSpaceNode.dim P

def register : Matrix (Space (p+e)) (Fin D) ℂ := fun i j =>
  insert (port size (mark ((layout P).symm j).2)) i ((layout P).symm j).1

theorem read (s : Workspace P) (i : Fin d) (a : Space (p+e)) :
    register P size mark a (basis P i s) = insert (port size (mark s)) a i := by
  simp [register,basis]

theorem initial (blank : mark none = zeros e) :
    register P size mark * initRegister P = insert (port size (zeros e)) := by
  ext i j : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (basis P j none) (Finset.mem_univ _)]
  · rw [read,blank]
    simp [initRegister,basis,V19CHVQueryExecution.origin,
      OwfCommit.V19CHVQueryExecution.includeBasis]
  · intro a _ ne
    have bad : (layout P).symm a ≠ (j,none) := fun eq => ne ((layout P).symm_apply_eq.mp eq)
    simp [initRegister,V19CHVQueryExecution.origin,
      OwfCommit.V19CHVQueryExecution.includeBasis,bad]

theorem entry (start : Workspace P → Bits e) (blank : start none = zeros e)
    (l : Steps (p+e)) (s : Workspace P) :
    V19FlowProofLocal.block (typed size e l) (mark s) =
      expose P s ((register P size mark)ᴴ * run l * register P size start) := by
  rw [matrix,expose, Matrix.mul_assoc _ (register P size start),
    initial P size start blank]
  ext i j : 1
  rw [Matrix.submatrix_apply,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,V19EmitProofRegister.read,id_eq]

end
end OwfCommit.V19EmitProofRegister
