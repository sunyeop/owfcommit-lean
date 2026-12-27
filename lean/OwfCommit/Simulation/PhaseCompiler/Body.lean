import OwfCommit.Simulation.PhaseCompiler.Children

/-! One iteration of the pending-node processor. No hidden recursion in the program. -/
namespace OwfCommit.RewindCompilerBody

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
open RewindCompilerChildren
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def leaf (three inv : Bool) : List Atom :=
  if three then
    [.bit true, .bit true, .bit false, .bit false, .bit inv,
      .digits .head, .bit false, .digits .start, .bit false, .digits .target, .bit false]
  else
    [.bit true, .bit false, .bit true, .bit true, .bit inv,
      .digits .head, .bit false, .digits .target, .bit false]

def leafGate (N : Node) (three : Bool) :=
  if three then Raw.toffoli N.head N.start N.target else Raw.cnot N.head N.target

def emitLeaf (three inv : Bool) : Code := write (leaf three inv) ▷ₛ wipe

def core (inv : Bool) : Code :=
  guardDec .count (emitLeaf false inv) (guardDec .count (emitLeaf true inv) (expandNode inv))

def body (inv : Bool) : Code := readNode ▷ₛ core inv

def walk (inv : Bool) : Code := unaryLoop .jobs (body inv)

theorem leaf_bits (p t : ℕ) (N : Node) (three inv : Bool) :
    expand (localRegs p t N 0 0 0) (leaf three inv) = packet inv (leafGate N three) := by
  cases three
  · change _ = true :: false :: true :: true :: inv ::
      (unary N.head ++ (unary N.target ++ []))
    simp [expand,leaf,localRegs,bits,unary_ones,List.append_assoc]
  · change _ = true :: true :: false :: false :: inv ::
      (unary N.head ++ (unary N.start ++ (unary N.target ++ [])))
    simp [expand,leaf,localRegs,bits,unary_ones,List.append_assoc]

variable {p t q : ℕ} {N : Node} (h : N.Fits q) (hp : p ≤ q) (ht : t ≤ q)

include h hp ht in
theorem emit_run (three inv : Bool) (u w : Word) :
    Runs (emitLeaf three inv) (bank (localRegs p t N 0 0 0) u w)
      (bank (base p t) u w) (packet inv (leafGate N three)) (67*q+29) := by
  have output := write_run (bounded h hp ht (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    u w (leaf three inv)
  rw [leaf_bits] at output
  have step := output.thenDo (wipe_run h p t u w (Nat.zero_le _) (Nat.zero_le _))
  rw [List.append_nil] at step
  apply step.weaken
  cases three
  · rw [show (leaf false inv).length = 9 from rfl]
    omega
  · rw [show (leaf true inv).length = 11 from rfl]
    omega

theorem readMore {n k : ℕ} {u w z : Word} {τ : Bank Cell} {c d : Code}
    (go : Runs d (bank (localRegs p t N n 0 0) u w) τ z k) :
    Runs (guardDec .count c d) (bank (localRegs p t N (n+1) 0 0) u w) τ z (k+1) := by
  apply on_succ (n := n) rfl
  rwa [update_count]

include h hp ht in
theorem small_run (e : N.count ≤ 1) (inv : Bool) (u w : Word) :
    Runs (body inv) (bank (base p t) u (fields N ++ w))
      (bank (base p t) u w) (traceBits inv N.gates) (77*q+36) := by
  have start := read_run h p t u w
  rcases (show N.count = 0 ∨ N.count = 1 by omega) with z|z
  · rw [z] at start
    have finish : Runs (core inv) (bank (localRegs p t N 0 0 0) u w)
        (bank (base p t) u w) (packet inv (leafGate N false)) (67*q+29+1) :=
      on_zero rfl (emit_run h hp ht false inv u w)
    rw [Node.gates,ite_eq_left z,single]
    exact (start.thenDo finish).weaken (by omega)
  · rw [z] at start
    have finish : Runs (core inv) (bank (localRegs p t N 1 0 0) u w)
        (bank (base p t) u w) (packet inv (leafGate N true)) (67*q+29+1+1) :=
      readMore (on_zero rfl (emit_run h hp ht true inv u w))
    rw [Node.gates,ite_eq_right (by omega : N.count ≠ 0),ite_eq_left z,single]
    exact (start.thenDo finish).weaken (by omega)

include h hp ht in
theorem big_run (e : 2 ≤ N.count) (inv : Bool) (u w : Word) :
    Runs (body inv) (bank (base p t) u (fields N ++ w))
      (bank (base p t) u (four inv (frame N.left) (frame N.right) ++ w)) [] (256*q+109) := by
  have start := read_run h p t u w
  have z : N.count = (N.count - 2) + 2 := by omega
  rw [z] at start
  have finish : Runs (core inv) (bank (localRegs p t N (N.count-2+2) 0 0) u w)
      (bank (base p t) u (four inv (frame N.left) (frame N.right) ++ w)) [] (246*q+102+1+1) :=
    readMore (readMore (expand_run h hp ht z u w inv))
  exact (start.thenDo finish).weaken (by omega)

end OwfCommit.RewindCompilerBody
