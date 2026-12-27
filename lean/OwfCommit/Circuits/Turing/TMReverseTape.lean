import OwfCommit.Circuits.Turing.TMReverseBase
import Mathlib.Logic.Function.Basic

/-! The head of each work tape points at the top element. A push moves
left first, then writes. A pop erases the old cell before moving right.
All coordinates to the left of the head are blank at instruction boundaries.
-/
namespace OwfCommit.CircuitTMReverse

@[simp] theorem load_head (w : Word) : load w 0 = w.head? := by
  cases w <;> rfl

theorem move_old (a : Tape) (m : Motion) :
    update a (a 0) m = fun j => a (j+m.shift) := by
  funext j
  rw [update]
  split
  · rename_i eq
    rw [eq]
  · rfl

@[simp] theorem idle (a : Tape) : update a (a 0) .stay = a := by
  rw [move_old]
  simp [Motion.shift]

theorem push (w : Word) (b : Bool) :
    update (update (load w) (load w 0) .left) (some b) .stay = load (b::w) := by
  rw [move_old]
  funext j
  by_cases neg : j < 0
  · simp [update,Motion.shift,load,neg,show j ≠ 0 by omega,show j + (-1) < 0 by omega]
  by_cases atHead : j = 0
  · subst j
    rfl
  have nonneg : ¬ j + (-1) < 0 := by omega
  have idx : j.toNat = (j + (-1)).toNat + 1 := by omega
  simp [update,Motion.shift,load,neg,atHead,nonneg,idx]

theorem pop (w : Word) (b : Bool) :
    update (load (b::w)) none .right = load w := by
  funext j
  by_cases neg : j < 0
  · by_cases last : j + 1 = 0
    · simp [update,Motion.shift,last,load,neg]
    · simp [update,Motion.shift,last,load,neg,show j+1 < 0 by omega]
  have idx : (j+1).toNat = j.toNat + 1 := by omega
  simp [update,Motion.shift,load,neg,show j+1 ≠ 0 by omega,
    show ¬ j+1 < 0 by omega,idx]

variable {T : Type} [DecidableEq T]

/-- A motion vector that moves just the selected head. -/
def aim (s : T) (d : Motion) (i : T) : Motion := if i = s then d else .stay

theorem one_tape (a : T → Tape) (s : T) (b : Symbol) (d : Motion) :
    (fun i => update (a i) (if i = s then b else a i 0) (aim s d i)) =
      Function.update a s (update (a s) b d) := by
  funext i
  by_cases h : i = s <;> simp [aim,h]

theorem write_one (a : T → Tape) (s : T) (b : Symbol) :
    (fun i => update (a i) (if i = s then b else a i 0) .stay) =
      Function.update a s (update (a s) b .stay) := by
  funext i
  by_cases h : i = s <;> simp [h]

theorem move_one (a : T → Tape) (s : T) (d : Motion) :
    (fun i => update (a i) (a i 0) (aim s d i)) =
      Function.update a s (update (a s) (a s 0) d) := by
  funext i
  by_cases h : i = s <;> simp [aim,h]

end OwfCommit.CircuitTMReverse
