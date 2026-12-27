import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

/-!
# Deterministic multitape Turing transducers

Each two-way infinite tape has one head and alphabet blank, 0, 1.
An integer coordinate is relative to that head. A single transition sees
one symbol on each tape, writes one on each, moves each head at most one
cell, and can append one output bit. The control and set of tapes are
finite. Neither the input size nor a time counter is available to the table.

The inductive execution relation has no clock. A successful halt exposes
the output, while a rejecting halt discards it. A bounded evaluator also
distinguishes failure to reach a halt from reaching a rejecting halt.
-/
namespace OwfCommit.CircuitTMReverse

abbrev Word := List Bool
abbrev Symbol := Option Bool
abbrev Tape := ℤ → Symbol

inductive Motion where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

def Motion.shift : Motion → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

def load (w : Word) : Tape := fun j =>
  if j < 0 then none else w[j.toNat]?

/-- First write at the old head, then translate coordinates to the new head. -/
def update (a : Tape) (s : Symbol) (m : Motion) : Tape := fun j =>
  if j + m.shift = 0 then s else a (j + m.shift)

inductive Instruction (T Q : Type) where
  | halt (success : Bool)
  | move (q : Q) (write : T → Symbol) (motion : T → Motion) (emit : Option Bool)

structure Config (T Q : Type) where
  state : Q
  cells : T → Tape

inductive Event (T Q : Type) where
  | stop (success : Bool)
  | next (cfg : Config T Q) (emit : Option Bool)

structure TM (T Q : Type) where
  tracks : Fintype T
  states : Fintype Q
  eqTrack : DecidableEq T
  input : T
  initial : Q
  table : Q → (T → Symbol) → Instruction T Q

structure Halt where
  output : Option Word
  steps : ℕ
  deriving Repr, DecidableEq

def Halt.finish (ok : Bool) : Halt := ⟨if ok then some [] else none,1⟩

def Halt.prepend (b : Option Bool) (h : Halt) : Halt :=
  ⟨h.output.map (b.toList ++ ·),h.steps+1⟩

variable {T Q : Type}

def Config.read (x : Config T Q) : T → Symbol := fun i => x.cells i 0

namespace TM

variable (A : TM T Q)

def single (w : Word) : T → Word :=
  let _ := A.eqTrack
  fun i => if i = A.input then w else []

def start (u : T → Word) : Config T Q := ⟨A.initial,fun i => load (u i)⟩

def step (x : Config T Q) : Event T Q :=
  match A.table x.state x.read with
  | .halt ok => .stop ok
  | .move q s m b => .next ⟨q,fun i => update (x.cells i) (s i) (m i)⟩ b

/-- A finite execution is witnessed by the actual sequence of moves ending
at the first halt. Its step count includes that halt. -/
inductive Executes : Config T Q → Halt → Prop where
  | stop {x ok} (done : A.step x = .stop ok) : Executes x (Halt.finish ok)
  | next {x y e h} (move : A.step x = .next y e) (tail : Executes y h) :
      Executes x (Halt.prepend e h)

def eval : ℕ → Config T Q → Option Halt
  | 0, _ => none
  | k+1, x =>
    match A.step x with
    | .stop success => some (Halt.finish success)
    | .next y b => (eval k y).map (Halt.prepend b)

def run (k : ℕ) (u : T → Word) : Option Halt := A.eval k (A.start u)

def halts (u : T → Word) (h : Halt) : Prop := A.Executes (A.start u) h

theorem eval_sound {k : ℕ} {x : Config T Q} {h : Halt} (ok : A.eval k x = some h) :
    A.Executes x h ∧ h.steps ≤ k := by
  induction k generalizing x h with
  | zero => simp [eval] at ok
  | succ k ih =>
    rw [eval] at ok
    split at ok
    · rename_i success step
      cases ok
      exact ⟨.stop step,Nat.succ_le_succ (Nat.zero_le k)⟩
    · rename_i y b step
      obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨run,bound⟩ := ih done
      exact ⟨.next step run,Nat.succ_le_succ bound⟩

theorem Executes.eval {x : Config T Q} {h : Halt} {k : ℕ}
    (run : A.Executes x h) (bound : h.steps ≤ k) : A.eval k x = some h := by
  induction run generalizing k with
  | stop done =>
    cases k with
    | zero => simp [Halt.finish] at bound
    | succ k => rw [TM.eval,done]
  | next move _ ih =>
    cases k with
    | zero => simp [Halt.prepend] at bound
    | succ k =>
      rw [TM.eval,move]
      exact congrArg (Option.map _) (ih (Nat.le_of_succ_le_succ bound))

theorem run_iff (k : ℕ) (u : T → Word) (h : Halt) :
    A.run k u = some h ↔ A.halts u h ∧ h.steps ≤ k :=
  ⟨A.eval_sound,fun ⟨run,bound⟩ => Executes.eval A run bound⟩

theorem unique {u : T → Word} {h j : Halt} (a : A.halts u h) (b : A.halts u j) : h = j := by
  have x := (A.run_iff (h.steps+j.steps) u h).mpr ⟨a,Nat.le_add_right _ _⟩
  have y := (A.run_iff (h.steps+j.steps) u j).mpr ⟨b,Nat.le_add_left _ _⟩
  exact Option.some.inj (x.symm.trans y)

end TM

/-- A single finite machine halts on unary size input alone, with its
worst-case running time bounded by one polynomial at every size. -/
def Uniform (family : ℕ → Word) : Prop :=
  ∃ (T Q : Type) (A : TM T Q) (c k : ℕ), ∀ n, ∃ cost : ℕ, cost ≤ c*(n+1)^k ∧
    A.halts (A.single (List.replicate n true)) ⟨some (family n),cost⟩

end OwfCommit.CircuitTMReverse
