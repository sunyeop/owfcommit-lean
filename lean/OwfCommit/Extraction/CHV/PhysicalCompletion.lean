import OwfCommit.Extraction.CHV.FullSpaceNode
import OwfCommit.Extraction.CHV.PhysicalPhase

/-! The initialized sender response does not determine the CHV Record
operation. Two possible full-space queries differ only on nonblank columns,
yet the average of their conjugated reply projectors changes. -/
namespace OwfCommit.CHVPhysicalCompletion

open Matrix RewindCircuit SimulatorCost
open FiniteGateSet FiniteFlagPhase CHVPhysicalPhase
open scoped ComplexOrder MatrixOrder
noncomputable section

private def polarity (row : Bool) : ℂ := if row then -1 else 1

/-- The Hadamard query with an optional input sign on the second column. -/
def query (row : Bool) : Operator 2 :=
  (Real.sqrt 2)⁻¹ • !![1,polarity row;1,-polarity row]

def replyZero : Operator 2 := Matrix.diagonal fun i => if i = 0 then 1 else 0

private theorem half_square : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
  rw [← pow_two,inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem query_gram (row : Bool) : (query row)ᴴ * query row = 1 := by
  unfold query
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,half_square]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> cases row <;>
    norm_num [polarity,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul]

theorem query_blank (row : Bool) (i : Fin 2) : query row i 0 = query false i 0 := by
  fin_cases i <;> cases row <;> rfl

def rowWord (row : Bool) : WireWord 1 :=
  (if row then recordSign [] 0 else []) ++ [stepOf (.h 0)]

private theorem qubitBasis (bit : Bool) : basis 1 (fun _ => bit) = if bit then 1 else 0 := by
  cases bit <;> decide

private theorem qubitBasis_at (i : Fin 2) : (basis 1).symm i 0 = (i == 1) := by
  fin_cases i
  · change (basis 1).symm 0 0 = false
    have atZero := congrArg (fun i : Fin 2 => (basis 1).symm i 0) (qubitBasis false)
    simpa using atZero.symm
  · change (basis 1).symm 1 0 = true
    have atOne := congrArg (fun i : Fin 2 => (basis 1).symm i 0) (qubitBasis true)
    simpa using atOne.symm

private theorem h_word :
    run ([stepOf (.h (0 : Fin 1))] : WireWord 1) = query false := by
  ext i j : 1
  simp only [run,Matrix.one_mul,step_forward,Local.denote]
  have entry := h_entry (0 : Fin 1) ((basis 1).symm i) ((basis 1).symm j)
  have vacuous : ∀ b : {j : Fin 1 // j ≠ 0}, (basis 1).symm i b.val = (basis 1).symm j b.val := by
    intro b
    exact (b.property (Subsingleton.elim _ _)).elim
  simp only [Equiv.apply_symm_apply] at entry
  split at entry
  · rw [qubitBasis_at,qubitBasis_at] at entry
    rw [entry]
    fin_cases i <;> fin_cases j <;> norm_num [hMatrix,invSqrtTwo,query,polarity,Complex.real_smul]
  · rename_i impossible
    exact (impossible vacuous).elim

theorem query_fixed_gate_word (row : Bool) : run (rowWord row) = query row := by
  cases row
  · exact h_word
  · change run (recordSign [] (0 : Fin 1) ++ [stepOf (.h 0)]) = query true
    rw [run_append,h_word,recordSign_exact]
    simp only [run,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,qubitBasis_at]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [query,polarity,Complex.real_smul]

private def pulledReply (row : Bool) : Operator 2 := (query row)ᴴ * replyZero * query row

private theorem pulledReply_eq (row : Bool) :
    pulledReply row = (1/2 : ℝ) • !![1,polarity row;polarity row,1] := by
  unfold pulledReply query
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,half_square]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> cases row <;>
    norm_num [polarity,replyZero,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.real_smul]

/-- The CHV zero-label bias, averaging the two possible rows. -/
def bias (rows : Bool → Bool) : Operator 2 :=
  (1/2 : ℝ) • (pulledReply (rows false) + pulledReply (rows true)) - (1/2 : ℝ) • (1 : Operator 2)

private theorem bias_constant :
    bias (fun _ => false) = pulledReply false - (1/2 : ℝ) • (1 : Operator 2) := by
  unfold bias
  rw [smul_add,← add_smul,show (1/2 : ℝ) + 1/2 = 1 by norm_num,one_smul]

private theorem bias_mixed : bias id = 0 := by
  unfold bias
  simp only [id_eq,pulledReply_eq]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [polarity,Matrix.one_apply,Complex.real_smul]

def recordWeight (rows : Bool → Bool) : ℂ :=
  let K := CHVIdealStrategy.recordSuccess (bias rows) (24/25 : ℝ)
  (Kᴴ * K) 0 0

/-- All amplitudes of the blank-start query agree at both rows. For the
same two-row alphabet and noise `1/50`, the zero-label Record weight changes
from `1/5` to zero. The choice of coherent full-space query matters. -/
theorem same_initialized_query_different_record :
    (∀ row i, query row i 0 = query false i 0) ∧
    recordWeight (fun _ => false) = (1/5 : ℂ) ∧ recordWeight id = 0 := by
  refine ⟨query_blank,?_,?_⟩
  · unfold recordWeight
    rw [bias_constant]
    have W := (CHVFullSpaceNode.record_noncommutation false).1
    simpa [pulledReply,query,polarity,replyZero] using W
  · simp [recordWeight,bias_mixed,CHVIdealStrategy.recordSuccess]

end
end OwfCommit.CHVPhysicalCompletion
