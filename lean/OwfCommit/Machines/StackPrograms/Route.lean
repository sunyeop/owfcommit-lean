import OwfCommit.Machines.StackPrograms.Lower
import OwfCommit.Machines.StackPrograms.Unary

/-! Redirect output to a fresh stack or retain the original output while relocating the stacks. -/
namespace OwfCommit.StackProgramRoute

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S T L : Type} [DecidableEq S] [DecidableEq T]

def routeOp (f : S → T) (dst : Option T) : Op S L → Op T L
  | .go j => .go j
  | .put i b j => .put (f i) b j
  | .read i next => .read (f i) next
  | .out b j => dst.elim (.out b j) (fun t => .put t b j)

def route (f : S → T) (dst : Option T) (B : Block S) : Block T where
  PC := B.PC
  finite := B.finite
  entry := B.entry
  table j := routeOp f dst (B.table j)

def passed (dst : Option T) (bits : Word) := if dst.isSome then [] else bits

structure Routing (f : S → T) (dst : Option T) (store : Bank S → Word → Bank T) : Prop where
  lookup : ∀ σ x i, store σ x (f i) = σ i
  change : ∀ σ x i w, wr (store σ x) (f i) w = store (wr σ i w) x
  emit : ∀ σ x b, match dst with
    | none => store σ x = store σ (b :: x)
    | some t => wr (store σ x) t (b :: store σ x t) = store σ (b :: x)

variable {f : S → T} {dst : Option T} {store : Bank S → Word → Bank T}
    (h : Routing f dst store)

include h in
theorem routed_step (σ : Bank S) (x : Word) (op : Op S L) :
    let a := op.act σ
    (routeOp f dst op).act (store σ x) =
      (a.1,store a.2.1 (a.2.2.reverse ++ x),passed dst a.2.2) := by
  have empty : passed dst [] = [] := by simp [passed]
  cases op with
  | go j => simp [Op.act,routeOp,empty]
  | put i b j =>
    simp only [Op.act,routeOp,h.lookup,List.reverse_nil,List.nil_append,empty]
    exact congrArg (fun a => (j,a,[])) (h.change σ x i (b::σ i))
  | read i next =>
    simp only [Op.act,routeOp,h.lookup]
    cases a : σ i with
    | nil => simp [empty]
    | cons b bs =>
      simp only [List.reverse_nil,List.nil_append,empty]
      exact congrArg (fun a => (next (some b),a,[])) (h.change σ x i bs)
  | out b j =>
    have m := h.emit σ x b
    cases dst with
    | none => exact congrArg (fun a => (j,a,[b])) m
    | some t => exact congrArg (fun a => (j,a,[])) m

include h in
theorem routed_path {B : Block S} {i : Option B.PC} {σ τ : Bank S} {w : Word} {k : ℕ}
    (p : Path B i σ τ w k) (x : Word) :
    Path (route f dst B) i (store σ x) (store τ (w.reverse ++ x)) (passed dst w) k := by
  induction p generalizing x with
  | done σ =>
    have empty : passed dst [] = [] := by simp [passed]
    rw [empty]
    exact .done _
  | @more i j σ τ υ bits out n head tail ih =>
    have m := routed_step h σ x (B.table i)
    rw [head] at m
    have append : passed dst (bits++out) = passed dst bits ++ passed dst out := by
      cases dst <;> simp [passed]
    rw [List.reverse_append,List.append_assoc,append]
    exact .more m (ih _)

include h in
theorem routed_run {B : Block S} {σ τ : Bank S} {w : Word} {k : ℕ}
    (p : Runs B σ τ w k) (x : Word) :
    Runs (route f dst B) (store σ x) (store τ (w.reverse ++ x)) (passed dst w) k := by
  obtain ⟨n,le,r⟩ := p
  exact ⟨n,le,routed_path h r x⟩

end OwfCommit.StackProgramRoute
