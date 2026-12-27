import OwfCommit.Circuits.RowOperators.Prepare

/-! Conjugate the simultaneous blank exchange by the physical preparation.
For each fixed query only its own summand acts. The one-row reflection
is the same conjugation used by the CHV query word theorem. -/
namespace OwfCommit.RowOperatorTransport

open Matrix ClassicalInteraction SimulatorCost HeavyParentInstrument
open RowOperatorSpec (Setup)
open RowOperatorMark (marked apart)
open RowOperatorColumns (rail difference reflect)
open RowOperatorPrepare (prepare start prepared fixes transported)
open CHVFullSpaceNode (layout initRegister gate gate_initialized)
open CHVQueryExecution (Sender origin)
open CHVQueryReflection (columns)
open ProverResponseLaw (insert)
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

local instance (w : ℕ) : DecidableEq (Bits w) := Classical.decEq _

variable {p k w d : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
    (S : Setup P p k)
local notation "U" => run (prepare S)
local notation "F[" h "]" => insert (marked S h)
local notation "A[" h "," b "]" => insert (rail S.dim k h b)
local notation "D[" h "]" => difference S.dim k h

def sender (h : Bits w) : Matrix (Fin (2^(p+k+w+2))) (Sender P) ℂ :=
  (F[h]).submatrix (Equiv.refl _) (layout P)

theorem sender_mul {T : Type} (h : Bits w) (B : Matrix (Sender P) T ℂ) :
    sender S h * B = F[h] * B.submatrix (layout P).symm id := by
  ext i j : 1
  simp only [Matrix.mul_apply,sender,Matrix.submatrix_apply,Equiv.refl_apply,id_eq]
  exact Fintype.sum_equiv (layout P) _ _ (fun x => by simp)

theorem gram (h : Bits w) : (sender S h)ᴴ * sender S h = 1 := by
  rw [sender,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    OwfCommit.NativeResponseSectors.insert_gram,Matrix.submatrix_one_equiv]

theorem sender_origin (h : Bits w) : sender S h * origin P = A[h,false] := by
  rw [sender_mul]
  exact start S h

theorem sender_columns (h : Bits w) :
    U * A[h,true] = sender S h * columns P h := by
  rw [sender_mul,prepared,gate_initialized]
  rfl

theorem single (h : Bits w) :
    (U * ResponseReflection.matrix A[h,false] A[h,true] * Uᴴ) * F[h] =
      F[h] * gate P h := by
  have e : (U * ResponseReflection.matrix (sender S h * origin P) A[h,true] * Uᴴ) *
      sender S h = sender S h * CHVQueryExecution.gate P h :=
    CHVQueryReflection.implemented P h (sender S h) (gram S h)
      (MeasuredGateError.wordUnitary (prepare S)) A[h,true]
      (by rw [sender_origin]; exact fixes S h) (sender_columns S h)
  rw [sender_origin,sender_mul] at e
  ext i j : 1
  have v := congrFun (congrFun e i) ((layout P).symm j)
  simpa only [sender,gate,Matrix.mul_apply,Matrix.submatrix_apply,Equiv.refl_apply,
    Equiv.apply_symm_apply,id_eq] using v

theorem foreign {h g : Bits w} (ne : g ≠ h) :
    (D[g] * (D[g])ᴴ) * (Uᴴ * F[h]) = 0 := by
  have orth := ResponseReflection.disjoint (marked S g) (marked S h) (apart S ne)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (D[g])ᴴ,← Matrix.conjTranspose_mul,
    transported,Matrix.conjTranspose_mul,Matrix.mul_assoc _ (F[g])ᴴ,orth,
    Matrix.mul_zero,Matrix.mul_zero]

theorem restrict (h : Bits w) :
    reflect S.dim k w * (Uᴴ * F[h]) =
      ResponseReflection.matrix A[h,false] A[h,true] * (Uᴴ * F[h]) := by
  rw [reflect,Matrix.sub_mul,Matrix.sum_mul,Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
  · rw [ResponseReflection.matrix,Matrix.sub_mul]
    rfl
  · exact fun g _ ne => foreign S ne

theorem transported_gate (h : Bits w) :
    U * (reflect S.dim k w * (Uᴴ * F[h])) = F[h] * gate P h := by
  rw [restrict,← Matrix.mul_assoc,← Matrix.mul_assoc,single]

end
end OwfCommit.RowOperatorTransport
