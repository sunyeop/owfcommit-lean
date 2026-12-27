import OwfCommit.Recording.Controller.Commands

/-! Clamp oversized classical inputs to empty values. On a genuine
trajectory the size witness proves that no replacement occurs. -/
namespace OwfCommit.RecorderControllerGuard

open ClassicalInteraction StackProgramCode
open WordAlgorithmJoin WordAlgorithmCalc
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History)
open WordAlgorithmPredicate (natLt iteWord)
open HonestImplementationBits (len)
open TargetReductionSchedule (Num)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

abbrev Short {α : Type} (code : α → Word) (L : ℕ) := {x : α // (code x).length ≤ L+1}

def limit {α : Type} (code : α → Word) (base : α) (small : (code base).length ≤ 1)
    (L : ℕ) (x : α) : Short code L :=
  if h : L+1 < (code x).length then ⟨base,small.trans (Nat.le_add_left 1 L)⟩
  else ⟨x,le_of_not_gt h⟩

abbrev trace := limit record [] (by decide)
abbrev message := limit (id : Word → Word) [] (by decide)

theorem restore {α : Type} {code : α → Word} {base : α} {small : (code base).length ≤ 1}
    {L : ℕ} {x : α} (ok : (code x).length ≤ L+1) :
    (limit code base small L x).val = x := by
  unfold limit
  rw [dite_eq_right (not_lt.mpr ok)]

variable {X : Type} {r L : X → ℕ} {u : X → Word}

theorem compute {α : X → Type} (code : ∀ x, α x → Word) (base : ∀ x, α x)
    (small : ∀ x, (code x (base x)).length ≤ 1)
    (f : ∀ x, α x) (input : Fits r u) (bound : Num r u L)
    (empty : Computes r u (fun x => code x (base x))) (values : Computes r u (fun x => code x (f x))) :
    Computes r u (fun x => code x (limit (code x) (base x) (small x) (L x) (f x)).val) := by
  apply (iteWord input (natLt input (plus input bound (number input 1)) (len input values))
    empty values).output
  intro x
  unfold limit
  split <;> rfl

end
end OwfCommit.RecorderControllerGuard
