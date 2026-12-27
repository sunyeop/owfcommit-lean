import OwfCommit.Quantum.InstrumentDilation

/-! The canonical dilation swaps the initialized and recorded copies of
the input space, fixing their common orthogonal complement pointwise. -/
namespace OwfCommit.TrialWireUnitary

open ClassicalInteraction Matrix
open InstrumentDilation (embed zeroEmbedding blank workspace coordinate embed_isometry)
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d)

abbrev start := zeroEmbedding d (blank J)

theorem start_isometry : (start J)ᴴ * start J = 1 := by
  ext i j : 1
  simp [start,zeroEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]

theorem disjoint : (start J)ᴴ * embed J = 0 := by
  ext i j : 1
  have h : embed J (finProdFinEquiv (i,blank J)) j = 0 :=
    InstrumentDilation.embed_coordinate J i j none
  simp [start,zeroEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,h]

theorem disjoint' : (embed J)ᴴ * start J = 0 := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose (disjoint J)

def diff := start J - embed J

theorem gram : (diff J)ᴴ * diff J = 1 + 1 := by
  rw [diff,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    start_isometry,disjoint,disjoint',embed_isometry,sub_zero,zero_sub,sub_neg_eq_add]

def swap : Operator (d * workspace J) := 1 - diff J * (diff J)ᴴ

theorem adjoint : (swap J)ᴴ = swap J := by simp [swap]

theorem square : swap J * swap J = 1 := by
  have h : (diff J * (diff J)ᴴ) * (diff J * (diff J)ᴴ) =
      diff J * (diff J)ᴴ + diff J * (diff J)ᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (diff J) (diff J)ᴴ (diff J),
      gram,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul]
  rw [swap, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h]
  abel

def unitary : Matrix.unitaryGroup (Fin (d * workspace J)) ℂ :=
  ⟨swap J, Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose,adjoint,square])⟩

@[simp] theorem unitary_adjoint :
    (unitary J : Operator (d * workspace J))ᴴ = (unitary J : Operator (d * workspace J)) :=
  adjoint J

theorem unitary_initialized :
    (unitary J : Operator (d * workspace J)) * zeroEmbedding d (blank J) = embed J := by
  change swap J * start J = _
  have h : (diff J)ᴴ * start J = 1 := by
    rw [diff,Matrix.conjTranspose_sub,Matrix.sub_mul,start_isometry,disjoint',sub_zero]
  rw [swap,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one,diff,sub_sub_cancel]

theorem unitary_recorded :
    (unitary J : Operator (d * workspace J)) * embed J = start J := by
  rw [← unitary_initialized J,← Matrix.mul_assoc]
  change swap J * swap J * start J = _
  rw [square,Matrix.one_mul]

end
end OwfCommit.TrialWireUnitary
