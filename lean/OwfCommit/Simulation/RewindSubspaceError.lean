import OwfCommit.Circuits.Gates.QubitSubspace
import OwfCommit.Simulation.UniformRewind

/-! A physical stage can leave the initialized subspace by a small amplitude.
The reverse pass has the same error on that subspace, even when a rounded
gate does not preserve it. The full circuit is evaluated on actual qubits. -/
namespace OwfCommit.RewindSubspaceError
open SimulatorCost Matrix RewindCircuit UniformRewind
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false

open private OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one from OwfCommit.Simulation.Implementation.ApproximateWord

variable {G H : GateSet} {w m : ℕ} (E : Rect w m)

def error (a : List (Step H m)) (i : List (Step G w)) : ℝ := ‖run a * E - E * run i‖

private theorem right_contract {p b : ℕ} (X : Rect b p) (R : Operator b) (normR : ‖R‖ ≤ 1) :
    ‖X*R‖ ≤ ‖X‖ := (Matrix.l2_opNorm_mul _ _).trans (by simpa using mul_le_mul_of_nonneg_left normR (norm_nonneg X))

private theorem left_contract {p b : ℕ} (L : Operator p) (X : Rect b p) (normL : ‖L‖ ≤ 1) :
    ‖L*X‖ ≤ ‖X‖ := (Matrix.l2_opNorm_mul _ _).trans (by simpa using mul_le_mul_of_nonneg_right normL (norm_nonneg X))

theorem append (a b : List (Step H m)) (i j : List (Step G w)) :
    error E (a++b) (i++j) ≤ error E a i + error E b j := by
  unfold error
  rw [run_append,run_append]
  have eq : run b * run a * E - E * (run j * run i) =
      run b * (run a * E - E * run i) + (run b * E - E * run j) * run i := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add
    (left_contract _ _ (OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one _ (run_unitary b)))
    (right_contract _ _ (OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one _ (run_unitary i))))

theorem adjoint (a : List (Step H m)) (i : List (Step G w)) :
    error E (backward a) (backward i) ≤ error E a i := by
  unfold error
  rw [run_backward,run_backward]
  let U := run a
  let V := run i
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self
    (⟨U,mem_unitaryGroup_iff.mpr (run_unitary a)⟩ : unitaryGroup (Fin m) ℂ)
  have v : V * Vᴴ = 1 := run_unitary i
  have eq : Uᴴ * E - E * Vᴴ = -(Uᴴ * (U * E - E * V) * Vᴴ) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U (E * Vᴴ),u,v,Matrix.one_mul,Matrix.mul_one,neg_sub]
  change ‖Uᴴ * E - E * Vᴴ‖ ≤ _
  rw [eq,norm_neg]
  exact (right_contract _ _ (by rw [Matrix.l2_opNorm_conjTranspose]; exact
    OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one _ (run_unitary i))).trans
    (left_contract _ _ (by rw [Matrix.l2_opNorm_conjTranspose]; exact
      OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one _ (run_unitary a)))

theorem rewind {d : ℕ} {C : Circuit d} (K : Code G C) (inc : Rect (d*C.workspace) m)
    (emit : Stage → StageOutput H m) :
    error inc (generate emit).word K.word ≤ errorSum (fun s => error inc (emit s).word (referenceStage K s)) := by
  let F := (emit .dilation).word
  let M := (emit .matchPhase).word
  let Z := (emit .zeroPhase).word
  rw [generate_word,Code.word]
  change error inc (F++M++backward F++Z++F) (K.dilation++K.matchPhase++backward K.dilation++K.zeroPhase++K.dilation) ≤ _
  have h1 := append inc F M K.dilation K.matchPhase
  have h2 := append inc (F++M) (backward F) (K.dilation++K.matchPhase) (backward K.dilation)
  have h3 := append inc (F++M++backward F) Z (K.dilation++K.matchPhase++backward K.dilation) K.zeroPhase
  have h4 := append inc (F++M++backward F++Z) F (K.dilation++K.matchPhase++backward K.dilation++K.zeroPhase) K.dilation
  have hi := adjoint inc F K.dilation
  change _ ≤ 3*error inc F K.dilation + error inc M K.matchPhase + error inc Z K.zeroPhase
  linarith only [h1,h2,h3,h4,hi]

end
end OwfCommit.RewindSubspaceError
