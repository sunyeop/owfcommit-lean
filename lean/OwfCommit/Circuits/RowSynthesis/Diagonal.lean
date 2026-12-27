import OwfCommit.Recording.PhaseProbes.Predicate
import OwfCommit.Circuits.RowSynthesis.Fourier

/-! Entrywise Boolean phase formulas for all the controlled signs.
They use the same bit read on an arbitrary, possibly dirty workspace. -/
namespace OwfCommit.RowSynthesisDiagonal

open Matrix ClassicalInteraction HeavyParentInstrument
open RowSynthesisMark RowSynthesisMoments RowSynthesisCoin RowSynthesisProjection
open CHVFullSpaceNode CHVIdealStrategy
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A Z : Type} [DecidableEq A] [DecidableEq Z] {n w d : ℕ}

theorem mark_entry (f : Bits n → Z → Bool) (x y : (A × Bits n) × Z) :
    mark A f x y = if x = y then (phase (f x.1.2 x.2) : ℂ) else 0 := by
  rcases x with ⟨⟨i,h⟩,z⟩
  rcases y with ⟨⟨j,k⟩,u⟩
  by_cases e : z = u
  · subst u
    by_cases a : h = k
    · subst k
      by_cases b : i = j <;>
        simp [mark,layer,Matrix.blockDiagonal_apply,b,Complex.real_smul]
    · simp [mark,layer,Matrix.blockDiagonal_apply,a]
  · simp [mark,Matrix.blockDiagonal_apply,e]

variable {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d) (c : Coin)
   (y : Bits (w+1))
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c

def reply (i : Fin D) := binary P ((layout P).symm i).2

theorem accept_entry (x z : Fin D × L) :
    (accept P c y + accept P c y - 1) x z = if x = z then
      (phase (PhaseProbePredicate.reject c y x.2.1 x.2.2 (reply P x.1)) : ℂ) else 0 := by
  rcases x with ⟨i,h,t⟩
  rcases z with ⟨j,k,u⟩
  by_cases e : (h,t) = (k,u)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    by_cases a : i = j
    · subst j
      rcases t with ⟨_ | b,v⟩
      · simp [accept,selectRow,bitRead,PhaseProbePredicate.reject,phase]
      · simp only [Matrix.sub_apply,Matrix.add_apply,accept,Matrix.blockDiagonal_apply,
          ite_true,selectRow,bitRead,binaryProjector,Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq,PhaseProbePredicate.reject,reply]
        cases want y h <;> cases binary P ((layout P).symm i).2 <;> cases b <;> norm_num [phase]
    · rcases t with ⟨_ | b,v⟩ <;> simp [accept,selectRow,bitRead,binaryProjector,
        a]
  · have n : (i,h,t) ≠ (j,k,u) := fun s => e (congrArg Prod.snd s)
    simp only [Matrix.sub_apply, Matrix.add_apply, accept, Matrix.blockDiagonal_apply,
      ite_eq_right e, Matrix.one_apply_ne n,ite_eq_right n,add_zero,sub_zero]

def sign (h : Bits w) : Operator D :=
  phase (want y h) • ((2:ℝ) • binaryProjector P false - 1)

theorem sign_entry (h : Bits w) (i j : Fin D) :
    sign P y h i j = if i = j then
      (phase (PhaseProbePredicate.twist y h (reply P i)) : ℂ) else 0 := by
  by_cases a : i = j
  · subst j
    unfold sign reply PhaseProbePredicate.twist binaryProjector
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq,Complex.real_smul,ite_true]
    cases want y h <;> cases binary P ((layout P).symm i).2 <;> norm_num [phase]
  · simp [sign,binaryProjector,a]

theorem twist_factor (h : Bits w) :
    RowSynthesisFourier.twist P y h = (gate P h)ᴴ * sign P y h * gate P h := by
  rw [RowSynthesisFourier.twist,RowSynthesisFourier.row_gate,sign,
    Matrix.mul_smul,Matrix.smul_mul]

end
end OwfCommit.RowSynthesisDiagonal
