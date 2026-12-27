import OwfCommit.Circuits.RowSynthesis.Block
import OwfCommit.Circuits.EffectBounds.Basic

/-! The rejected ancilla block is retained explicitly. Its measurement
routes to the abort report without synthesizing a square root of a
residual effect. -/
namespace OwfCommit.RowSynthesisTrial

open Matrix ClassicalInteraction HeavyParentInstrument EffectBound
open RowSynthesisProbe RowSynthesisMark RowSynthesisBlock
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 600000

variable {A B C Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] {n d : ℕ}

def rejected (K : Matrix A B ℂ) (M : Matrix A A ℂ) (V : Matrix B C ℂ) :=
  (1 - K*Kᴴ) * M * K * V

theorem splitting (K : Matrix A B ℂ) (M : Matrix A A ℂ)
    (g : Kᴴ * K = 1) (u : Mᴴ * M = 1) (V : Matrix B C ℂ) :
    (Kᴴ * M * K * V)ᴴ * (Kᴴ * M * K * V) +
    (rejected K M V)ᴴ * rejected K M V = Vᴴ * V := by
  have p : (1 - K*Kᴴ)ᴴ * (1 - K*Kᴴ) = 1 - K*Kᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ K,g]
    abel
  let W := M * K * V
  have w : Wᴴ * W = Vᴴ * V := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Mᴴ M,
      ← Matrix.mul_assoc Kᴴ K,u,g,Matrix.one_mul]
  calc
    _ = Wᴴ * (K * Kᴴ + (1-K*Kᴴ)ᴴ * (1-K*Kᴴ)) * W := by
      simp only [W,rejected,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    _ = _ := by rw [p,add_sub_cancel,Matrix.mul_one,w]

def spill (U : Matrix A A ℂ) (K : Matrix A B ℂ)
    (f : Bits n → Z → Bool) (V : Matrix B C ℂ) :=
  rejected (enter (walk U K) K n Z) (mark A f) V

theorem combined [Nonempty Z] (U : Matrix A A ℂ) (K : Matrix A B ℂ)
    (f : Bits n → Z → Bool) (u : Uᴴ * U = 1) (g : Kᴴ * K = 1) (V : Matrix B C ℂ) :
    (circuit U K f * V)ᴴ * (circuit U K f * V) +
    (spill U K f V)ᴴ * spill U K f V = Vᴴ * V :=
  splitting _ _ (enter_gram (walk_gram U K u g) g) (mark_gram _) V

variable {X Ω H : Type} [Fintype Ω] [Fintype H]

/-- Read the rejected register in the computational basis. Keep the
observed memory bits and forget the other fields. -/
def readBad (D : Matrix H (Fin d) ℂ) (mem : H → Fin d) (h : H) : Operator d :=
  fun i j => if i = mem h then D h j else 0

theorem readBad_gram (D : Matrix H (Fin d) ℂ) (mem : H → Fin d) :
    (∑ h, (readBad D mem h)ᴴ * readBad D mem h) = Dᴴ * D := by
  ext i j : 1
  rw [Matrix.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro h _
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (mem h) (Finset.mem_univ _)]
  · simp [Matrix.conjTranspose_apply,readBad]
  · intro a _ ne
    simp [readBad,ne]

def trial (success : Ω → Operator d) (out : Ω → Option X) (D : Matrix H (Fin d) ℂ)
    (mem : H → Fin d) (ok : (∑ a, (success a)ᴴ * success a) + Dᴴ * D = 1) :
    Program (Option X) d where
  Path := Ω ⊕ H
  pathFintype := inferInstance
  instrument :=
    { rank := fun _ => 1
      kraus := fun a _ => Sum.elim success (readBad D mem) a
      complete := by
        simp only [Fintype.sum_unique,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
          readBad_gram,ok] }
  report := Sum.elim out (fun _ => none)

theorem pull_trial (success : Ω → Operator d) (out : Ω → Option X)
    (D : Matrix H (Fin d) ℂ) (mem : H → Fin d)
    (ok : (∑ a, (success a)ᴴ * success a) + Dᴴ * D = 1)
    (E : Option X → Operator d) (abort : E none = 0) :
    pull (trial success out D mem ok) E = ∑ a, (success a)ᴴ * E (out a) * success a := by
  let F := Sum.elim success (readBad D mem)
  change (∑ a : Ω ⊕ H, ∑ _ : Fin 1, (F a)ᴴ * E (Sum.elim out (fun _ => none) a) * F a) = _
  simp only [F,Fintype.sum_unique,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,abort,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero,add_zero]

end
end OwfCommit.RowSynthesisTrial
