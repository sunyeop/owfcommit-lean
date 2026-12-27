import OwfCommit.Arguments.Permutations.PermutationTapeMachine
import OwfCommit.Arguments.Permutations.PermutationRankArithmetic

/-! A uniform Boolean gate generator for the chronological rank comparison. -/

namespace OwfCommit.PermutationGateWord

open PermutationTapeMachine

inductive Wire (w : ℕ) where
  | constant (value : Bool)
  | left (i : Fin w)
  | right (i : Fin w)
  | scratch (i : ℕ)

inductive Gate (w : ℕ) where
  | not (a : Wire w)
  | and (a b : Wire w)
  | or (a b : Wire w)
  | xnor (a b : Wire w)

structure Instruction (w : ℕ) where
  target : ℕ
  gate : Gate w

def read {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) : Wire w → Bool
  | .constant v => v
  | .left i => left i
  | .right i => right i
  | .scratch i => mem i

def eval {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) : Gate w → Bool
  | .not a => !read left right mem a
  | .and a b => read left right mem a && read left right mem b
  | .or a b => read left right mem a || read left right mem b
  | .xnor a b => read left right mem a == read left right mem b

def step {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) (cmd : Instruction w) : ℕ → Bool :=
  Function.update mem cmd.target (eval left right mem cmd.gate)

def execute {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) (word : List (Instruction w)) : ℕ → Bool :=
  word.foldl (step left right) mem

def output {w : ℕ} : ℕ → Wire w
  | 0 => .constant true
  | k+1 => .scratch (5*k+4)

/-- Append the five gates for one more leading bit. Each target index is
fresh and the only input from an earlier block is its last output. -/
def block {w : ℕ} (lower : ℕ) (i : Fin w) : List (Instruction w) :=
  let p := 5*lower
  [⟨p, .not (.left i)⟩,
   ⟨p+1, .and (.scratch p) (.right i)⟩,
   ⟨p+2, .xnor (.left i) (.right i)⟩,
   ⟨p+3, .and (.scratch (p+2)) (output lower)⟩,
   ⟨p+4, .or (.scratch (p+1)) (.scratch (p+3))⟩]

theorem block_correct {w : ℕ} (k : ℕ) (i : Fin w) (left right : Bits w) (mem : ℕ → Bool) :
    read left right (execute left right mem (block k i)) (output (k+1)) =
      ((!left i && right i) || ((left i == right i) && read left right mem (output k))) := by
  cases k <;> simp (disch := omega) only [block, execute, List.foldl_cons, List.foldl_nil,
    step, output, read, eval, Function.update_self, Function.update_of_ne]

/-- Compile a suffix first, then combine with its leading bit. The map from
local indices to wires is determined solely by the public input width. -/
def emit {w : ℕ} : (k : ℕ) → (Fin k → Fin w) → List (Instruction w)
  | 0, _ => []
  | k+1, pos => emit k (Fin.tail pos) ++ block k (pos 0)

theorem emit_correct {w k : ℕ} (pos : Fin k → Fin w) (left right : Bits w) (mem : ℕ → Bool) :
    read left right (execute left right mem (emit k pos)) (output k) =
      (compare (left ∘ pos) (right ∘ pos)).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have append : execute left right mem (emit (k+1) pos) =
        execute left right (execute left right mem (emit k (Fin.tail pos))) (block k (pos 0)) := by
      simp only [emit, execute, List.foldl_append]
    rw [append, block_correct, ih (Fin.tail pos)]
    rfl

@[simp] theorem emit_length {w k : ℕ} (pos : Fin k → Fin w) : (emit k pos).length = 5*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [emit, ih, block, Nat.mul_succ]

def word (w : ℕ) : List (Instruction w) := emit w id

theorem word_correct {w : ℕ} (left right : Bits w) :
    read left right (execute left right (fun _ => false) (word w)) (output w) =
      (compare left right).1 :=
  emit_correct id left right _

/-- The fixed-width gate generator implements the rank acceptance slot with
the public encoding of the largest valid rank at its right input. -/
def accepted {h : ℕ} (t : Trial h) : Bool :=
  read t (limit h) (execute t (limit h) (fun _ => false) (word (width h))) (output (width h))

theorem accepted_correct (h : ℕ) (t : Trial h) :
    accepted t = true ↔ (PermutationDecoder.binary (width h) t).val < h.factorial := by
  unfold accepted
  rw [word_correct, accept_correct]

theorem word_length (h : ℕ) : (word (width h)).length = 5 * width h := emit_length id

theorem word_length_le (h : ℕ) : (word (width h)).length ≤ 5*h^2 := by
  rw [word_length]
  apply Nat.mul_le_mul_left
  simpa only [one_mul] using PermutationDecoder.bits_bound h 1

def Wire.scratchRegisters {w : ℕ} : Wire w → List ℕ
  | .scratch i => [i]
  | _ => []

def Gate.scratchRegisters {w : ℕ} : Gate w → List ℕ
  | .not a => a.scratchRegisters
  | .and a b | .or a b | .xnor a b => a.scratchRegisters ++ b.scratchRegisters

/-- A reversible realization writes the Boolean gate value by XOR into a
fresh target. Each of its at most two controls keeps its original value. -/
def stepXor {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) (cmd : Instruction w) : ℕ → Bool :=
  Function.update mem cmd.target (xor (mem cmd.target) (eval left right mem cmd.gate))

def executeXor {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) (code : List (Instruction w)) : ℕ → Bool :=
  code.foldl (stepXor left right) mem

private theorem read_update {w : ℕ} (left right : Bits w) (mem : ℕ → Bool)
    (target : ℕ) (value : Bool) (wire : Wire w) (h : target ∉ wire.scratchRegisters) :
    read left right (Function.update mem target value) wire = read left right mem wire := by
  cases wire <;> simp_all [Wire.scratchRegisters, read, Function.update_of_ne, Ne.symm]

private theorem eval_update {w : ℕ} (left right : Bits w) (mem : ℕ → Bool)
    (target : ℕ) (value : Bool) (gate : Gate w) (h : target ∉ gate.scratchRegisters) :
    eval left right (Function.update mem target value) gate = eval left right mem gate := by
  cases gate
  · exact congrArg Bool.not (read_update _ _ _ _ _ _ h)
  all_goals
    simp only [Gate.scratchRegisters, List.mem_append, not_or] at h
    simp only [eval, read_update _ _ _ _ _ _ h.1, read_update _ _ _ _ _ _ h.2]

theorem stepXor_involutive {w : ℕ} (left right : Bits w) (cmd : Instruction w)
    (h : cmd.target ∉ cmd.gate.scratchRegisters) :
    Function.Involutive (fun mem => stepXor left right mem cmd) := by
  intro mem
  funext i
  by_cases hi : i = cmd.target
  · subst i
    dsimp only [stepXor]
    rw [eval_update _ _ _ _ _ _ h]
    simp
  · simp only [stepXor, Function.update_of_ne hi]

private theorem block_safe {w : ℕ} (k : ℕ) (i : Fin w) :
    ∀ cmd ∈ block k i, cmd.target < 5*(k+1) ∧ cmd.target ∉ cmd.gate.scratchRegisters := by
  cases k <;> simp (disch := omega) [block, output, Gate.scratchRegisters, Wire.scratchRegisters]
  repeat' apply And.intro <;> omega

theorem emit_safe {w k : ℕ} (pos : Fin k → Fin w) :
    ∀ cmd ∈ emit k pos, cmd.target < 5*k ∧ cmd.target ∉ cmd.gate.scratchRegisters := by
  induction k with
  | zero => simp [emit]
  | succ k ih =>
    intro cmd hc
    rw [emit, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨bound, safe⟩ := ih (Fin.tail pos) cmd hc
      exact ⟨by omega, safe⟩
    · exact block_safe k (pos 0) cmd hc

private theorem unchanged {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) (code : List (Instruction w))
    (j : ℕ) (h : ∀ cmd ∈ code, j ≠ cmd.target) : execute left right mem code j = mem j := by
  induction code generalizing mem with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [execute, List.foldl_cons]
    change execute left right (step left right mem cmd) rest j = mem j
    rw [ih _ (fun c hc => h c (List.mem_cons_of_mem cmd hc))]
    exact Function.update_of_ne (h cmd (List.mem_cons_self ..)) _ _

private theorem block_fresh {w : ℕ} (k : ℕ) (i : Fin w) (left right : Bits w) (mem : ℕ → Bool)
    (blank : ∀ j, 5*k ≤ j → mem j = false) :
    executeXor left right mem (block k i) = execute left right mem (block k i) := by
  simp (disch := omega) only [block, executeXor, execute, List.foldl_cons, List.foldl_nil,
    stepXor, step, Function.update_of_ne, blank, Bool.false_xor]

theorem emit_xor_eq {w k : ℕ} (pos : Fin k → Fin w) (left right : Bits w) (mem : ℕ → Bool)
    (blank : ∀ j, mem j = false) :
    executeXor left right mem (emit k pos) = execute left right mem (emit k pos) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [emit, executeXor, execute, List.foldl_append]
    change executeXor left right (executeXor left right mem (emit k (Fin.tail pos))) _ =
      execute left right (execute left right mem (emit k (Fin.tail pos))) _
    rw [ih (Fin.tail pos)]
    apply block_fresh
    intro j hj
    rw [unchanged, blank]
    intro cmd hc
    have := (emit_safe (Fin.tail pos) cmd hc).1
    omega

theorem word_reversible_correct {w : ℕ} (left right : Bits w) :
    read left right (executeXor left right (fun _ => false) (word w)) (output w) =
      (compare left right).1 := by
  rw [word, emit_xor_eq _ _ _ _ (by intro; rfl)]
  exact emit_correct id left right _

private theorem executeXor_reverse {w : ℕ} (left right : Bits w) (mem : ℕ → Bool)
    (code : List (Instruction w)) (h : ∀ cmd ∈ code, cmd.target ∉ cmd.gate.scratchRegisters) :
    executeXor left right (executeXor left right mem code) code.reverse = mem := by
  induction code generalizing mem with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [executeXor, List.foldl_cons, List.reverse_cons, List.foldl_append]
    change stepXor left right (executeXor left right (executeXor left right
      (stepXor left right mem cmd) rest) rest.reverse) cmd = mem
    rw [ih _ (fun c hc => h c (List.mem_cons_of_mem cmd hc))]
    exact stepXor_involutive left right cmd (h cmd (List.mem_cons_self ..)) mem

/-- Running the emitted gate word in reverse restores the original scratch
state. A caller may copy the accepting bit before this inverse pass. -/
theorem word_uncompute {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) :
    executeXor left right (executeXor left right mem (word w)) (word w).reverse = mem :=
  executeXor_reverse left right mem (word w) (fun cmd hc => (emit_safe id cmd hc).2)

/-- Compute the comparison, XOR the result into the output flag, and run the
same gates in reverse. The final field counts the two words and the copy. -/
def copyComparison {w : ℕ} (left right : Bits w) (mem : ℕ → Bool) (flag : Bool) :
    Bool × (ℕ → Bool) × ℕ :=
  let computed := executeXor left right mem (word w)
  let copied := xor flag (read left right computed (output w))
  (copied, executeXor left right computed (word w).reverse, 2 * (word w).length + 1)

theorem copyComparison_correct {w : ℕ} (left right : Bits w) (flag : Bool) :
    copyComparison left right (fun _ => false) flag =
      (xor flag (compare left right).1, fun _ => false, 10*w+1) := by
  simp only [copyComparison, word_reversible_correct, word_uncompute]
  simp only [word, emit_length, ← Nat.mul_assoc]

/-- Use the reversible comparison word in the sampler's first-accept update. -/
def advanceByGates {h : ℕ} (saved : Bool × Trial h) (tape : Trial h) : Bool × Trial h :=
  let valid := (copyComparison tape (limit h) (fun _ => false) false).1
  let take := !saved.1 && valid
  let data := Vector.ofFn fun i => (take && tape i) || (!take && saved.2 i)
  (saved.1 || valid, fun i => data[i.val]'i.isLt)

theorem advanceByGates_correct {h : ℕ} (saved : Bool × Trial h) (tape : Trial h) :
    advanceByGates saved tape = advance saved tape := by
  simp only [advanceByGates, copyComparison_correct, Bool.false_xor, advance, advanceMetered]

def finishByGates (h : ℕ) (saved : Bool × Trial h) : HamiltonianProtocol.Relabeling h :=
  if saved.1 then
    if valid : PermutationRankArithmetic.unsigned saved.2 < h.factorial then
      (PermutationRankArithmetic.decode h saved.2 valid).1
    else Equiv.refl _
  else Equiv.refl _

theorem finishByGates_correct (h : ℕ) (saved : Bool × Trial h) : finishByGates h saved = finish h saved := by
  unfold finishByGates finish
  split
  · split
    · rw [PermutationRankArithmetic.decode_correct, dite_eq_left ‹_›]
    · rw [dite_eq_right ‹_›]
  · rfl

def runByGates (h : ℕ) (tapes : List (Trial h)) : HamiltonianProtocol.Relabeling h :=
  finishByGates h (tapes.foldl advanceByGates (false, fun _ => false))

theorem runByGates_correct (h : ℕ) (tapes : List (Trial h)) : runByGates h tapes = run h tapes := by
  rw [runByGates, finishByGates_correct, show @advanceByGates h = @advance h from funext fun _ => funext fun _ =>
    advanceByGates_correct ..]
  rfl

end OwfCommit.PermutationGateWord
