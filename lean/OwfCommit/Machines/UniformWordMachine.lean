import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# A deterministic transducer with Boolean stacks

The program is a finite table. Each step executes one instruction and emits at most one
bit. The bound on the number of steps also bounds the length of every output, including
a serialized circuit.
-/
namespace OwfCommit.UniformWordMachine

/-- A pop branches on an empty stack, a zero or a one. Push and emit write literal bits. -/
inductive Instruction (Stack Label : Type) where
  | halt
  | jump (next : Label)
  | push (stack : Stack) (bit : Bool) (next : Label)
  | pop (stack : Stack) (empty zero one : Label)
  | emit (bit : Bool) (next : Label)

/-- A fixed finite instruction table. The index bounds enforce valid jump
targets and stack addresses. Label zero is the entry point. -/
structure Program where
  extraStacks : ℕ
  extraLabels : ℕ
  table : Vector (Instruction (Fin (extraStacks+1)) (Fin (extraLabels+1))) (extraLabels+1)

/-- The current label and stacks determine the next transition. Emitted bits are write-only. -/
structure Config (P : Program) where
  label : Fin (P.extraLabels+1)
  cells : Vector (List Bool) (P.extraStacks+1)

inductive Transition (P : Program) where
  | halt
  | advance (next : Config P) (emitted : Option Bool)

/-- The output in emission order and the number of instructions executed through the first
halt. -/
structure Result where
  output : List Bool
  steps : ℕ
  deriving Repr, DecidableEq

namespace Result

def prepend (bit : Option Bool) (tail : Result) : Result :=
  ⟨bit.elim tail.output (fun b => b :: tail.output), tail.steps+1⟩

theorem prepend_length (b : Option Bool) (tail : Result) :
    (prepend b tail).output.length ≤ tail.output.length+1 := by
  cases b <;> simp [prepend]

end Result

namespace Program

/-- Start at label zero with the input in reading order on stack zero and all other stacks
empty. -/
def start (P : Program) (input : List Bool) : Config P :=
  ⟨0, Vector.ofFn fun i => if i = 0 then input else []⟩

def step (P : Program) (cfg : Config P) : Transition P :=
  match P.table[cfg.label.val]'cfg.label.isLt with
  | .halt => .halt
  | .jump next => .advance {cfg with label := next} none
  | .push stack bit next =>
    .advance ⟨next, cfg.cells.set stack.val (bit :: cfg.cells[stack.val]'stack.isLt) stack.isLt⟩ none
  | .pop stack empty zero one =>
    match cfg.cells[stack.val]'stack.isLt with
    | [] => .advance {cfg with label := empty} none
    | bit :: rest => .advance ⟨if bit then one else zero, cfg.cells.set stack.val rest stack.isLt⟩ none
  | .emit bit next => .advance {cfg with label := next} (some bit)

/-- Fuel bounds execution. Every completed run counts its halt instruction
and returns the bits in emission order. An exhausted run has no result. -/
def eval (P : Program) : ℕ → Config P → Option Result
  | 0, _ => none
  | fuel+1, cfg =>
    match P.step cfg with
    | .halt => some ⟨[], 1⟩
    | .advance next bit => (eval P fuel next).map (Result.prepend bit)

/-- Run on a fresh input for at most `fuel` instructions. Returning `none` means the program
failed to halt within the bound. -/
def run (P : Program) (fuel : ℕ) (input : List Bool) : Option Result :=
  P.eval fuel (P.start input)

theorem eval_bounds (P : Program) (fuel : ℕ) (cfg : Config P) {out : Result}
    (h : P.eval fuel cfg = some out) : out.output.length ≤ out.steps ∧ out.steps ≤ fuel := by
  induction fuel generalizing cfg out with
  | zero => simp [eval] at h
  | succ fuel ih =>
    rw [eval] at h
    split at h
    · cases h
      simp
    · rename_i next bit transition
      obtain ⟨tail, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      have bounds := ih next hr
      exact ⟨(Result.prepend_length bit tail).trans (Nat.succ_le_succ bounds.1),
        Nat.succ_le_succ bounds.2⟩

theorem run_bounds (P : Program) {fuel : ℕ} {input : List Bool} {out : Result}
    (h : P.run fuel input = some out) : out.output.length ≤ out.steps ∧ out.steps ≤ fuel :=
  P.eval_bounds fuel (P.start input) h

theorem eval_more_fuel (P : Program) (fuel larger : ℕ) (cfg : Config P) {out : Result}
    (h : P.eval fuel cfg = some out) (le : fuel ≤ larger) : P.eval larger cfg = some out := by
  induction fuel generalizing larger cfg out with
  | zero => simp [eval] at h
  | succ fuel ih =>
    cases larger with
    | zero => omega
    | succ larger =>
      rw [eval] at h ⊢
      split at h
      · exact h
      · obtain ⟨tail, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih larger _ hr (Nat.le_of_succ_le_succ le)]
        rfl

/-- Increasing the instruction bound preserves both the output and the step count of a
completed run. -/
theorem run_more_fuel (P : Program) {fuel larger : ℕ} {input : List Bool} {out : Result}
    (h : P.run fuel input = some out) (le : fuel ≤ larger) : P.run larger input = some out :=
  P.eval_more_fuel fuel larger (P.start input) h le

end Program

/-- One program for all security parameters. Its coefficient and degree fix a worst-case
instruction bound depending only on `n`. -/
structure Machine where
  program : Program
  coefficient : ℕ
  degree : ℕ

namespace Machine

/-- The clock uses `n + 1` as the base of its polynomial, including at `n = 0`. -/
def fuel (M : Machine) (n : ℕ) : ℕ := M.coefficient*(n+1)^M.degree

def run (M : Machine) (n : ℕ) (input : List Bool) : Option Result :=
  M.program.run (M.fuel n) input

/-- Each output bit costs at least one step, and the total step count is bounded by the
public clock. -/
theorem run_bounds (M : Machine) {n : ℕ} {input : List Bool} {out : Result}
    (h : M.run n input = some out) : out.output.length ≤ out.steps ∧ out.steps ≤ M.fuel n :=
  M.program.run_bounds h

end Machine

/-- Copy any serialized word by alternating a stack read and a bit emission. -/
def copyProgram : Program :=
  ⟨0, 3, #v[.pop 0 3 1 2, .emit false 0, .emit true 0, .halt]⟩

private def copyState (label : Fin 4) (input : List Bool) : Config copyProgram :=
  { copyProgram.start input with label }

private theorem copy_read (bit : Bool) (rest : List Bool) :
    copyProgram.step (copyProgram.start (bit :: rest)) =
      .advance (copyState (if bit then 2 else 1) rest) none := by
  have updated : (copyProgram.start (bit :: rest)).cells.set 0 rest (by decide) =
      (copyProgram.start rest).cells := by
    apply Vector.ext
    intro i hi
    have hz : i = 0 := by change i < 1 at hi; omega
    subst i
    simp [Program.start]
  change Transition.advance ⟨if bit then 2 else 1,
    (copyProgram.start (bit :: rest)).cells.set 0 rest (by decide)⟩ none = _
  rw [updated]
  rfl

private theorem copy_emit (bit : Bool) (rest : List Bool) :
    copyProgram.step (copyState (if bit then 2 else 1) rest) =
      .advance (copyProgram.start rest) (some bit) := by
  cases bit <;> rfl

theorem copyProgram_run (input : List Bool) :
    copyProgram.run (2*(input.length+1)) input = some ⟨input, 2*(input.length+1)⟩ := by
  induction input with
  | nil => rfl
  | cons bit rest ih =>
    rw [List.length_cons, show 2*(rest.length+1+1) = 2*(rest.length+1)+1+1 by omega]
    change copyProgram.eval (2*(rest.length+1)+1+1) (copyProgram.start (bit :: rest)) = _
    rw [Program.eval, copy_read]
    change (copyProgram.eval (2*(rest.length+1)+1) (copyState (if bit then 2 else 1) rest)).map
      (Result.prepend none) = _
    rw [Program.eval, copy_emit]
    change ((copyProgram.run (2*(rest.length+1)) rest).map (Result.prepend (some bit))).map
      (Result.prepend none) = _
    rw [ih]
    rfl

def copyMachine : Machine := ⟨copyProgram, 2, 1⟩

theorem copyMachine_run (n : ℕ) (input : List Bool) (fits : input.length ≤ n) :
    copyMachine.run n input = some ⟨input, 2*(input.length+1)⟩ := by
  apply copyProgram.run_more_fuel (copyProgram_run input)
  simpa [copyMachine, Machine.fuel] using Nat.mul_le_mul_left 2 (Nat.succ_le_succ fits)

end OwfCommit.UniformWordMachine
