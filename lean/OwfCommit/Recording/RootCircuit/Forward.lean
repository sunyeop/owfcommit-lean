import OwfCommit.Recording.RootCircuit.Fine

/-! For a plan exact for all final matrices, no history can leak outside
the sender subspace. The physical realization therefore has the same
compressed Kraus columns after relabeling its workspace. -/
namespace OwfCommit.RootCircuitForward

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open MeasuredProgramPlan RepairOperation RootCircuitHistory
open SimulationBranchSpec (start finish Realization)
open CoherentSimulationPad (port zeros)
open ProverResponseLaw (insert)
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d D k t : ℕ} {X : Type} (P : Plan X D k) (e : Fin d ↪ Fin D)

private theorem no_escape {Y : Type} [Fintype Y] (U : Y → Operator D)
    (zero : ∀ H : Operator D, H * insert e = 0 →
      (∑ y, (U y)ᴴ * (Hᴴ * H) * U y).submatrix e e = 0) (p : Y) :
    U p * insert e = insert e * (U p).submatrix e e := by
  let H := (1 : Operator D) - insert e * (insert e)ᴴ
  have empty : H * insert e = 0 := by
    unfold H
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,RootCircuitHistory.gram,Matrix.mul_one,sub_self]
  let V := fun y => H * U y * ProverResponseLaw.insert e
  have vanish : ∑ y, (V y)ᴴ * V y = 0 := by
    have hz := zero H empty
    rw [submatrix_as_insert] at hz
    simpa only [V,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc] using hz
  have each : (V p)ᴴ * V p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => (Matrix.posSemidef_conjTranspose_mul_self (V y)).nonneg)).mp vanish p
        (Finset.mem_univ p)
  have h : V p = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp each
  dsimp only [V,H] at h
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul] at h
  rw [submatrix_as_insert]
  simpa only [Matrix.mul_assoc] using sub_eq_zero.mp h

variable [Fintype X] (I : Instrument X d) (ok : Exact e P t I)

include ok in
theorem path_map (p : Fine P t) :
    (tree P t).product p * insert e = insert e * small P e t p := by
  apply no_escape e (tree P t).product
  intro H empty
  have hz : (Hᴴ * H).submatrix e e = 0 := by
    rw [submatrix_as_insert,Matrix.mul_assoc,Matrix.mul_assoc,empty,Matrix.mul_zero,Matrix.mul_zero]
  have law := ok (fun _ => Hᴴ * H)
  rw [trace_paths] at law
  simpa only [ipull,hz,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero] using law

end
end OwfCommit.RootCircuitForward
