import OwfCommit.Simulation.PhaseCompiler.Atoms
import OwfCommit.Simulation.PhaseCompiler.Tree

/-! Read one pending node. Clear its local counters after executing it. -/
namespace OwfCommit.RewindCompilerFrame

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def base (p t : ℕ) : Values
  | .p => p
  | .t => t
  | _ => 0

def localRegs (p t : ℕ) (N : Node) (c l r : ℕ) : Values
  | .p => p
  | .t => t
  | .head => N.head
  | .start => N.start
  | .count => c
  | .target => N.target
  | .spare => N.spare
  | .left => l
  | .right => r
  | .iter => 0

def fields (N : Node) : Word :=
  unary N.head ++ unary N.start ++ unary N.count ++ unary N.target ++ unary N.spare

def frame (N : Node) : Word := true :: fields N

def readNode : Code :=
  (((field .head ▷ₛ field .start) ▷ₛ field .count) ▷ₛ field .target) ▷ₛ field .spare

def wipe : Code :=
  ((((reset .head ▷ₛ reset .start) ▷ₛ reset .target) ▷ₛ reset .spare) ▷ₛ reset .left) ▷ₛ reset .right

variable {p t q : ℕ} {N : Node} (h : N.Fits q)

include h in
theorem bounded (hp : p ≤ q) (ht : t ≤ q) {c l r : ℕ}
    (hc : c ≤ q) (hl : l ≤ q) (hr : r ≤ q) :
    Bounded (localRegs p t N c l r) q := by
  intro i
  cases i <;> simp only [localRegs,Node.Fits] at * <;> omega

include h in
theorem read_run (p t : ℕ) (u w : Word) :
    Runs readNode (bank (base p t) u (fields N ++ w))
      (bank (localRegs p t N N.count 0 0) u w) [] (10*q+5) := by
  let v := base p t
  let a := upd v .head N.head
  let b := upd a .start N.start
  let c := upd b .count N.count
  let d := upd c .target N.target
  let w1 := unary N.spare ++ w
  let w2 := unary N.target ++ w1
  let w3 := unary N.count ++ w2
  let w4 := unary N.start ++ w3
  have step := ((((field_run v u w4 .head N.head rfl).thenDo
    (field_run a u w3 .start N.start rfl)).thenDo
    (field_run b u w2 .count N.count rfl)).thenDo
    (field_run c u w1 .target N.target rfl)).thenDo
    (field_run d u w .spare N.spare rfl)
  have last : upd d .spare N.spare = localRegs p t N N.count 0 0 := by
    funext i
    cases i <;> rfl
  rw [last] at step
  simp only [fields,List.append_assoc]
  exact step.weaken (by unfold Node.Fits at h; omega)

include h in
theorem wipe_run (p t : ℕ) (u w : Word) {l r : ℕ} (hl : l ≤ q) (hr : r ≤ q) :
    Runs wipe (bank (localRegs p t N 0 l r) u w)
      (bank (base p t) u w) [] (12*q+6) := by
  let v := localRegs p t N 0 l r
  let a := upd v .head 0
  let b := upd a .start 0
  let c := upd b .target 0
  let d := upd c .spare 0
  let e := upd d .left 0
  have step := (((((reset_run v u w .head).thenDo (reset_run a u w .start)).thenDo
    (reset_run b u w .target)).thenDo (reset_run c u w .spare)).thenDo
    (reset_run d u w .left)).thenDo (reset_run e u w .right)
  have last : upd e .right 0 = base p t := by
    funext i
    cases i <;> rfl
  rw [last] at step
  exact step.weaken (by
    change 2*N.head+1+(2*N.start+1)+(2*N.target+1)+(2*N.spare+1)+(2*l+1)+(2*r+1) ≤ _
    unfold Node.Fits at h
    omega)

end OwfCommit.RewindCompilerFrame
