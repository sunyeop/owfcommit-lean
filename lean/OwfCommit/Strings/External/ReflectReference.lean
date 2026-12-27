import OwfCommit.Strings.External.ReflectClean

/-!
# Exact action with a reference system

A coherent reference may be arbitrarily correlated with the input.
In particular the two uses of the same physical reflection below do
not require any measurement, reset, or fresh copy of the input.
-/
namespace OwfCommit.LengthReflect

open ClassicalInteraction Matrix SimulatorCost
open StringCommitment (Sender Row)
open ArgumentImplementationPad (matrix)
open CHVBranchTransport (withRef embed embed_embed ref_intertwine)
open EdgeDephasing (selectionProjector)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable {m : ℕ → ℕ} (A : Sender m) (n : ℕ) (x : Row)

theorem self_adjoint : (reflection A n x)ᴴ = reflection A n x := by
  have h : (selectionProjector (A.accept n x.1 x.2))ᴴ =
      selectionProjector (A.accept n x.1 x.2) := by
    ext i j : 1
    simp only [selectionProjector,Matrix.diagonal_conjTranspose,Matrix.diagonal_apply]
    split <;> simp
  simp [reflection,effect,h,Matrix.mul_assoc]

theorem reflection_square : reflection A n x * reflection A n x = 1 := by
  let v := A.read n x.1 x.2
  let p := selectionProjector (A.accept n x.1 x.2)
  have hp : p * p = p := by
    unfold p selectionProjector
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have e : effect A n x * effect A n x = effect A n x := by
    change (run v)ᴴ * p * run v * ((run v)ᴴ * p * run v) = (run v)ᴴ * p * run v
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (run v),run_unitary,
      Matrix.mul_one,Matrix.mul_assoc _ p p,hp]
  rw [reflection,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,e]
  module

namespace Implementation

variable {A} (I : Implementation A)
local notation "J" => matrix (A.width n) (I.extra n x)
local notation "U" => run (I.steps n x)
local notation "R" => reflection A n x

theorem backward_clean : run (backward (I.steps n x)) * J = J * R := by
  calc
    _ = Uᴴ * (J * (R * R)) := by rw [run_backward,reflection_square,Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc J,← I.clean,← Matrix.mul_assoc,← Matrix.mul_assoc,gram,
        Matrix.one_mul,I.clean]

theorem clean_ref (r : ℕ) : withRef r U * withRef r J = withRef r J * withRef r R :=
  ref_intertwine _ _ _ (I.clean n x) r

theorem clean_joint {r : ℕ} (ρ : JointOperator (2^A.width n) r) :
    embed (withRef r U) (embed (withRef r J) ρ) =
      embed (withRef r J) (embed (withRef r R) ρ) := by
  rw [embed_embed,embed_embed,I.clean_ref]

theorem twice_joint {r : ℕ} (ρ : JointOperator (2^A.width n) r) :
    embed (withRef r U) (embed (withRef r U) (embed (withRef r J) ρ)) =
      embed (withRef r J) ρ := by
  rw [I.clean_joint,I.clean_joint,embed_embed (withRef r R)]
  have e : withRef r R * withRef r R = 1 := by
    rw [withRef,← Matrix.mul_kronecker_mul,reflection_square,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [e]
  simp [embed]

end Implementation
end
end OwfCommit.LengthReflect
