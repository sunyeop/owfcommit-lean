import OwfCommit.Extraction.SuccessBound.Trace
import OwfCommit.Extraction.SuccessBound.Vector

/-! Back-substitution through the honest tail. A completed transcript
returns labels in the image of the stopped prefix, with the remaining
index given exactly by the tail lookup. -/
namespace OwfCommit.ExtractionBoundLabels

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open CHVQueryExecution
open private OwfCommit.CHVQueryExecution.completeTranscript from OwfCommit.Extraction.CHV.QueryExecution
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {α β k m : ℕ}

def resize {a b : ℕ} (h : a = b) : Bits a ≃ Bits b where
  toFun x i := x (Fin.cast h.symm i)
  invFun y i := y (Fin.cast h i)
  left_inv _ := rfl
  right_inv _ := rfl

def targetIndex (k : ℕ) (cut : Fin (m+1)) : Bits (k+m) ≃ Bits ((k+(m-cut.val))+cut.val) :=
  resize (by rw [Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt)])

theorem targetIndex_eq (cut : Fin (m+1)) (x : Bits (k+m)) :
    targetIndex k cut x = OwfCommit.CHVIdealStrategy.targetFor cut x := rfl

def label (rounds : β+α = m) (p : PublicTranscript α (k+β)) (u : Bits (k+β)) : Bits (k+m) :=
  resize (by rw [Nat.add_assoc,rounds]) (lookup p u)

theorem label_inj (rounds : β+α = m) (p : PublicTranscript α (k+β)) :
    Function.Injective (label rounds p) := by
  intro u v e
  unfold label at e
  exact lookup_injective p ((resize _).injective e)

theorem label_eq (cut : Fin (m+1)) (p : PublicTranscript cut.val (k+(m-cut.val)))
    (u : Bits (k+(m-cut.val))) :
    label (Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt)) p u =
      (targetIndex k cut).symm (lookup p u) := rfl

private theorem resize_cons {a b : ℕ} (h : a = b) (row s : Bits a) (c : Bool) :
    cons (xor c (innerProduct (by rw [← h]; exact row : Bits b) (resize h s))) (resize h s) =
      resize (congrArg Nat.succ h) (cons (xor c (innerProduct row s)) s) := by
  subst b
  rfl

theorem lookup_append (p : PublicTranscript α (k+β)) (τ : PublicTranscript β k) (z : Bits k) :
    lookup (appendTail β k α p τ) z = label (m := β+α) rfl p (lookup τ z) := by
  induction α with
  | zero => rfl
  | succ α ih =>
    rcases p with ⟨⟨row,c⟩,p⟩
    simp only [appendTail,lookup,ih]
    exact resize_cons (Nat.add_assoc k β α) row (lookup p (lookup τ z)) c

theorem lookup_completed (rounds : β+α = m) (p : PublicTranscript α (k+β))
    (τ : PublicTranscript β k) (z : Bits k) :
    lookup (OwfCommit.CHVQueryExecution.completeTranscript rounds
      (appendTail β k α p τ)) z = label rounds p (lookup τ z) := by
  subst m
  exact lookup_append p τ z

end
end OwfCommit.ExtractionBoundLabels
