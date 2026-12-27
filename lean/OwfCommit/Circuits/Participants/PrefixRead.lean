import OwfCommit.Machines.WordAlgorithms.Pair
import OwfCommit.Machines.WordAlgorithms.Mul

/-!
# Reading a bounded prefix of a tagged query

An input has a fixed number of arbitrary tag bits, then the public unary
size, a delimiter and an unrestricted suffix. The source stack is restored
after reading the header. A second pass emits only the requested number of
bits. Its residual input stays on the stack and is never flushed.
-/
namespace OwfCommit.CircuitPrefix

open StackProgramCode StackProgramBranches StackProgramUnary
open StackProgramLower StackProgramCopy WordAlgorithmPair
open WordAlgorithmMove WordAlgorithmCalc
local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Source, unary header, read limit and reversed tag. -/
def row (w u v t : Word) : Mem := fun i =>
  if i = 0 then w else if i = 1 then u else if i = 2 then v else if i = 3 then t else []

@[simp] theorem src (w u v t : Word) : row w u v t 0 = w := rfl
@[simp] theorem size (w u v t : Word) : row w u v t 1 = u := rfl
@[simp] theorem cap (w u v t : Word) : row w u v t 2 = v := rfl
@[simp] theorem tag (w u v t : Word) : row w u v t 3 = t := rfl

@[simp] theorem set_src (w u v t x : Word) : wr (row w u v t) 0 x = row x u v t := by
  funext i
  by_cases h : i = 0 <;> simp [h,row,wr]

@[simp] theorem set_size (w u v t x : Word) : wr (row w u v t) 1 x = row w x v t := by
  funext i
  by_cases h : i = 1 <;> simp [h,row,wr]

@[simp] theorem set_cap (w u v t x : Word) : wr (row w u v t) 2 x = row w u x t := by
  funext i
  by_cases h : i = 2 <;> simp [h,row,wr]

@[simp] theorem set_tag (w u v t x : Word) : wr (row w u v t) 3 x = row w u v x := by
  funext i
  by_cases h : i = 3 <;> simp [h,row,wr]

theorem free (w u v : Word) : Vacant (row w u v []) 3 := by
  intro i hi
  simp [row,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]

theorem initial (w : Word) : init (0 : ℕ) w = row w [] [] [] := by
  funext i
  simp [init,row]

def saveBit : Proc := branch 0 fun x => x.elim (idle ℕ) (put 3)

def stash : ℕ → Proc
  | 0 => idle ℕ
  | k+1 => saveBit ▷ₛ stash k

private theorem saveBit_run (b : Bool) (w t : Word) :
    Runs saveBit (row (b::w) [] [] t) (row w [] [] (b::t)) [] 2 := by
  apply branch_pop (σ := row (b::w) [] [] t) (s := 0) (a := w) (b := b) rfl
  change Runs (put 3 b) (wr (row (b::w) [] [] t) 0 w) _ [] 1
  rw [set_src]
  have push := put_run (row w [] [] t) 3 b
  change Runs _ _ (wr (row w [] [] t) 3 (b::t)) _ _ at push
  rwa [set_tag] at push

theorem stash_run (h w t : Word) :
    Runs (stash h.length) (row (h ++ w) [] [] t)
      (row w [] [] (h.reverse ++ t)) [] (2*h.length+1) := by
  induction h generalizing t with
  | nil => exact idle_run _
  | cons b h ih =>
    rw [List.length_cons,stash,List.reverse_cons,List.append_assoc,
      show 2*(h.length+1)+1 = 2+(2*h.length+1) by omega]
    exact (saveBit_run b (h ++ w) t).thenDo (ih (b::t))

/-- Print the public size, restoring the entire original input in stack 0,
including the arbitrary tag bits and delimiter. Stack 2 holds its own
copy of the unary size for the subsequent limit computation. -/
def prepare (d : ℕ) : Proc :=
  stash d ▷ₛ move 0 1 ▷ₛ copy 1 4 2 ▷ₛ put 0 false ▷ₛ
    printBack 1 0 ▷ₛ out ℕ false ▷ₛ reverseOnto 3 0

theorem prepare_run (n : ℕ) (h w : Word) :
    Runs (prepare h.length) (init 0 (h ++ pack n w))
      (row (h ++ pack n w) [] (ones n) []) (pack n []) (4*h.length+10*n+8) := by
  have a := stash_run h (pack n w) []
  rw [List.append_nil] at a
  have b := split_run (σ := row (pack n w) [] [] h.reverse)
    (s := 0) (k := 1) (n := n) (t := w) (by decide) rfl rfl
  rw [set_src,set_size] at b
  have c := copy_run (σ := row w (ones n) [] h.reverse)
    (s := 1) (a := 4) (b := 2) (n := n) (by decide) (by decide) (by decide) rfl rfl
  rw [cap,List.append_nil,set_cap] at c
  have e := put_run (row w (ones n) (ones n) h.reverse) 0 false
  change Runs _ _ (wr (row w (ones n) (ones n) h.reverse) 0 (false::w)) _ _ at e
  rw [set_src] at e
  have f := print_run (σ := row (false::w) (ones n) (ones n) h.reverse)
    (s := 1) (a := 0) (n := n) (by decide) rfl
  rw [src,set_size,set_src] at f
  have g := out_run (row (pack n w) [] (ones n) h.reverse) false
  have j := reverse_run (σ := row (pack n w) [] (ones n) h.reverse)
    (s := 3) (a := 0) (x := h.reverse) (by decide) rfl
  rw [src,List.length_reverse,List.reverse_reverse,set_tag,set_src] at j
  rw [initial]
  exact (a.thenDo (b.thenDo (c.thenDo (e.thenDo (f.thenDo (g.thenDo j)))))).weaken (by omega)

def emitBit : Proc := branch 0 fun x => x.elim (idle ℕ) (out ℕ)

def emitPrefix : Proc := unaryLoop 2 emitBit

private theorem emitBit_run (w v : Word) :
    Runs emitBit (row w [] v []) (row w.tail [] v []) (w.take 1) 2 := by
  cases w with
  | nil =>
    apply branch_empty rfl
    exact idle_run _
  | cons b w =>
    apply branch_pop (σ := row (b::w) [] v []) (s := 0) (a := w) (b := b) rfl
    change Runs (out ℕ b) (wr (row (b::w) [] v []) 0 w) _ [b] 1
    rw [set_src]
    exact out_run _ _

/-- Padding the remaining counter iterations with idle steps when the input
is shorter does not append any extra output. -/
theorem emitPrefix_run (k : ℕ) (w : Word) :
    Runs emitPrefix (row w [] (ones k) []) (row (w.drop k) [] [] [])
      (w.take k) (3*k+1) := by
  induction k generalizing w with
  | zero => exact repeat_empty rfl
  | succ k ih =>
    have tick := emitBit_run w (ones k)
    have read : row w [] (ones (k+1)) [] 2 = true::ones k := cons_ones k
    rw [← set_cap w [] (ones (k+1)) [] (ones k)] at tick
    have loop := unary_more read tick (ih w.tail)
    have out : w.take 1 ++ w.tail.take k = w.take (k+1) := by cases w <;> simp
    have rest : w.tail.drop k = w.drop (k+1) := by cases w <;> simp
    rw [out,rest] at loop
    exact loop.weaken (by omega)

end OwfCommit.CircuitPrefix
