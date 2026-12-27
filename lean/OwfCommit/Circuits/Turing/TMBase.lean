import Mathlib.Data.Fin.Basic

/-!
# A uniform circuit generator with a single Turing tape

The independent controller has one two-way infinite tape over blank, 0 and
1, finite control and a write-only output. The head starts on the first
input symbol. Missing cells in either direction are blank. Explicitly
writing blank in the middle of the tape does not shift any other cells.
The public size determines a worst-case clock, including the halting test.
The size itself is not an extra input to the transition table.
-/
namespace OwfCommit.CircuitTM

abbrev Symbol := Option Bool

inductive Direction where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

structure Action (Q : Type) where
  next : Q
  write : Symbol
  move : Direction
  emit : Option Bool
  deriving Repr

/-- The list on the right starts at the head. Both lists are ordered
outwards, starting with the nearest represented cell. -/
structure Tape where
  left : List Symbol
  right : List Symbol
  deriving Repr

def Tape.load (w : List Bool) : Tape := ⟨[],w.map some⟩

def Tape.read (t : Tape) : Symbol := t.right.headD none

def Tape.step (t : Tape) (s : Symbol) : Direction → Tape
  | .left => ⟨t.left.tail,t.left.headD none :: s :: t.right.tail⟩
  | .stay => ⟨t.left,s :: t.right.tail⟩
  | .right => ⟨s :: t.left,t.right.tail⟩

/-- The initial state is 0. A missing transition is a successful halt.
The finite table is fixed before the size and input are supplied. -/
structure Generator where
  states : ℕ
  table : Fin (states+1) → Symbol → Option (Action (Fin (states+1)))
  coefficient : ℕ
  degree : ℕ

namespace Generator

variable (G : Generator)

def fuel (n : ℕ) : ℕ := G.coefficient * (n+1)^G.degree

def eval : ℕ → Fin (G.states+1) → Tape → Option (List Bool)
  | 0, _, _ => none
  | k+1, q, t =>
    match G.table q t.read with
    | none => some []
    | some a => (eval k a.next (t.step a.write a.move)).map (a.emit.toList ++ ·)

def run (n : ℕ) (w : List Bool) : Option (List Bool) :=
  G.eval (G.fuel n) 0 (.load w)

theorem eval_length (k : ℕ) (q : Fin (G.states+1)) (t : Tape) {v : List Bool}
    (h : G.eval k q t = some v) : v.length ≤ k := by
  induction k generalizing q t v with
  | zero => simp [eval] at h
  | succ k ih =>
    rw [eval] at h
    split at h
    · cases h
      simp
    · rename_i a _
      obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp h
      have bound := ih _ _ done
      cases a.emit <;> simp <;> omega

theorem length (n : ℕ) (w : List Bool) {v : List Bool}
    (h : G.run n w = some v) : v.length ≤ G.fuel n :=
  G.eval_length _ _ _ h

/-- Any worst-case upper clock gives the same result on an execution
that halts earlier. This applies independently to each input word. -/
theorem eval_more {k m : ℕ} {q : Fin (G.states+1)} {t : Tape} {v : List Bool}
    (h : G.eval k q t = some v) (le : k ≤ m) : G.eval m q t = some v := by
  induction k generalizing m q t v with
  | zero => simp [eval] at h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [eval] at h ⊢
      split at h
      · exact h
      · obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih done (Nat.le_of_succ_le_succ le)]
        rfl

end Generator
end OwfCommit.CircuitTM
