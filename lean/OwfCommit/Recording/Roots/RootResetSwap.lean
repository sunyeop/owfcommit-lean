import OwfCommit.Recording.Roots.RootBankResetReference
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Coherent implementation of the root reset. A private register is
initialized in the blank work basis. SWAP keeps the old root workspace
in that register, so the implementation can be reversed before discarding it. -/
namespace OwfCommit.RootResetSwap

open ClassicalInteraction Matrix SourceRootReadout RetainedWorkspace HeavyWorkspaceSender
open scoped Classical
noncomputable section

open private OwfCommit.RootBankReset.clear OwfCommit.RootBankReset.clearSmall
  OwfCommit.RootBankReset.splitLayout OwfCommit.RootBankReset.zeros from OwfCommit.Recording.Roots.RootBankReset

section Swap

variable {w s : ℕ} (layout : Layout w s)

/-- Swap the designated work coordinates with the private environment,
leaving all kept coordinates untouched. -/
def permutation : Equiv.Perm (Fin layout.dim × Fin w) where
  toFun z := (layout.coordinates.symm (z.2,(layout.coordinates z.1).2),(layout.coordinates z.1).1)
  invFun z := (layout.coordinates.symm (z.2,(layout.coordinates z.1).2),(layout.coordinates z.1).1)
  left_inv z := by simp
  right_inv z := by simp

theorem permutation_apply (a : Fin w) (x : Fin s) (b : Fin w) :
    permutation layout (layout.coordinates.symm (a,x),b) =
      (layout.coordinates.symm (b,x),a) := by
  simp [permutation]

@[simp] theorem permutation_symm : (permutation layout).symm = permutation layout := rfl

/-- The forward reset gate is a unitary permutation of the system and the
private environment. -/
def gate : unitaryGroup (Fin layout.dim × Fin w) ℂ :=
  ⟨(permutation layout).permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr (by
    change ((permutation layout).permMatrix ℂ)ᴴ * (permutation layout).permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one])⟩

theorem gate_involution : ((gate layout : JointOperator layout.dim w)ᴴ) = (gate layout : JointOperator layout.dim w) := by
  change ((permutation layout).permMatrix ℂ)ᴴ = (permutation layout).permMatrix ℂ
  rw [Matrix.conjTranspose_permMatrix]
  rfl

/-- Embed the input with a blank private environment, apply the SWAP and
read the old workspace index from the environment. -/
def environmentKraus (blank old : Fin w) : Operator layout.dim :=
  fun a b => (gate layout : Matrix _ _ ℂ) (a,old) (b,blank)

theorem environmentKraus_eq (blank old : Fin w) :
    environmentKraus layout blank old = (OwfCommit.RootBankReset.clear layout blank).kraus () old := by
  ext i j : 1
  obtain ⟨⟨a,x⟩,rfl⟩ := layout.coordinates.symm.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := layout.coordinates.symm.surjective j
  change ((permutation layout).permMatrix ℂ) (layout.coordinates.symm (a,x),old)
      (layout.coordinates.symm (b,y),blank) =
        layout.extend layout (Matrix.single blank old 1) (layout.coordinates.symm (a,x)) (layout.coordinates.symm (b,y))
  rw [Layout.extend_entry]
  simp only [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,permutation_apply]
  by_cases h : x = y <;> simp [h,Matrix.single,eq_comm,and_comm]

/-- Forgetting the private SWAP output recovers the reset on each joint
operator, with an arbitrary external reference. -/
theorem joint_channel (blank : Fin w) {r : ℕ} (ρ : JointOperator layout.dim r) :
    (∑ old : Fin w, extendReference layout.dim r (environmentKraus layout blank old) * ρ *
      (extendReference layout.dim r (environmentKraus layout blank old))ᴴ) =
        (OwfCommit.RootBankReset.clear layout blank).branch () ρ := by
  simp only [environmentKraus_eq]
  rfl

end Swap

section Root

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (slots ref : ℕ)

private abbrev split := OwfCommit.RootBankReset.splitLayout J slots ref
abbrev OldSlots := Fin (Fintype.card (Fin slots → Work J))

/-- A fresh private bank has the same basis as the root work slots. -/
def blankEnvironment : OldSlots J slots :=
  Fintype.equivFin _ (OwfCommit.RootBankReset.zeros J slots)

def resetGate : unitaryGroup (Fin (dim J slots ref) × OldSlots J slots) ℂ :=
  gate (split J slots ref)

/-- Each physical root-reset Kraus operator is the corresponding block
of the coherent SWAP with a blank input environment. -/
theorem reset_kraus (old : OldSlots J slots) :
    (fun a b => (resetGate J slots ref : Matrix _ _ ℂ) (a,old) (b,blankEnvironment J slots)) =
      (RootBankReset.reset J slots ref).kraus () old :=
  environmentKraus_eq (split J slots ref) (blankEnvironment J slots) old

theorem reset_joint_channel {r : ℕ} (ρ : JointOperator (dim J slots ref) r) :
    (∑ old : OldSlots J slots,
      let K := fun a b => (resetGate J slots ref : Matrix _ _ ℂ) (a,old) (b,blankEnvironment J slots)
      extendReference _ r K * ρ * (extendReference _ r K)ᴴ) =
        (RootBankReset.reset J slots ref).branch () ρ :=
  joint_channel (split J slots ref) (blankEnvironment J slots) ρ

end Root

end
end OwfCommit.RootResetSwap
