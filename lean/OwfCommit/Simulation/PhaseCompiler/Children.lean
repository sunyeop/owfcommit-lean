import OwfCommit.Simulation.PhaseCompiler.Frame
import OwfCommit.Simulation.PhaseCompiler.Bits

/-! Expand one internal node in forward order or in reverse order. -/
namespace OwfCommit.RewindCompilerChildren

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def bisect : Code :=
  (halves (.reg .count) (.reg .left) (.reg .right) ▷ₛ inc .left) ▷ₛ inc .right

def childA : List Atom :=
  [.bit true, .digits .head, .bit false, .digits .start, .bit false,
    .digits .left, .bit false, .digits .spare, .bit false, .digits .target, .bit false]

def childB : List Atom :=
  [.bit true, .digits .spare, .bit false, .digits .start, .digits .left, .bit false,
    .digits .right, .bit false, .digits .target, .bit false, .digits .head, .bit false]

def four {α : Type} (inv : Bool) (a b : List α) :=
  if inv then b ++ a ++ b ++ a else a ++ b ++ a ++ b

def expandNode (inv : Bool) : Code := bisect ▷ₛ push (four inv childA childB) ▷ₛ wipe

theorem update_count (p t : ℕ) (N : Node) (n m : ℕ) :
    upd (localRegs p t N n 0 0) .count m = localRegs p t N m 0 0 := by
  funext i
  cases i <;> rfl

theorem bisect_run (p t : ℕ) (N : Node) (u w : Word) {n : ℕ} (e : N.count = n+2) :
    Runs bisect (bank (localRegs p t N n 0 0) u w)
      (bank (localRegs p t N 0 N.left.count N.right.count) u w) [] (4*n+3) := by
  let v := localRegs p t N n 0 0
  let a := upd v .count 0
  let b := upd a .left ((n+1)/2)
  let c := upd b .right (n/2)
  let d := upd c .left ((n+1)/2+1)
  have split := halves_run (σ := bank v u w) (s := Cell.reg .count)
    (a := .reg .left) (b := .reg .right) (by decide) (by decide) (by decide) n rfl
  have result : both (bank v u w) (.reg .count) (.reg .left) (.reg .right) n = bank c u w := by
    unfold both
    rw [show bank v u w (.reg .left) = [] from rfl,show bank v u w (.reg .right) = [] from rfl,
      List.append_nil,List.append_nil,bank_nil,bank_reg,bank_reg]
  rw [result] at split
  have step := (split.thenDo (inc_run c u w .left)).thenDo (inc_run d u w .right)
  have last : upd d .right (d .right+1) = localRegs p t N 0 N.left.count N.right.count := by
    have left : N.left.count = (n+1)/2+1 := by simp only [Node.left,e]; omega
    have right : N.right.count = n/2+1 := by simp only [Node.right,e]; omega
    rw [left,right]
    funext i
    cases i <;> rfl
  rw [last] at step
  exact step

theorem children (p t : ℕ) (N : Node) (inv : Bool) :
    expand (localRegs p t N 0 N.left.count N.right.count) (four inv childA childB) =
    four inv (frame N.left) (frame N.right) := by
  let v := localRegs p t N 0 N.left.count N.right.count
  have a : expand v childA = frame N.left := by
    simp [expand,childA,v,localRegs,frame,fields,Node.left,bits,unary_ones,List.append_assoc]
  have b : expand v childB = frame N.right := by
    simp [expand,childB,v,localRegs,frame,fields,Node.left,Node.right,bits,unary_ones,
      ones_add,-List.replicate_append_replicate,List.append_assoc]
  dsimp only [v] at a b
  cases inv <;> simp only [four,Bool.false_eq_true,↓reduceIte,expand_append,a,b]

variable {p t q n : ℕ} {N : Node}

theorem expand_run (h : N.Fits q) (hp : p ≤ q) (ht : t ≤ q) (e : N.count = n+2)
    (u w : Word) (inv : Bool) :
    Runs (expandNode inv) (bank (localRegs p t N n 0 0) u w)
      (bank (base p t) u (four inv (frame N.left) (frame N.right) ++ w)) [] (246*q+102) := by
  have hl : N.left.count ≤ q := by
    simp only [Node.left,Node.Fits] at *
    omega
  have hr : N.right.count ≤ q := by
    simp only [Node.right,Node.Fits] at *
    omega
  have put4 := push_run (bounded h hp ht (Nat.zero_le _) hl hr) u w (four inv childA childB)
  rw [children] at put4
  have step := (bisect_run p t N u w e).thenDo
    (put4.thenDo (wipe_run h p t u _ hl hr))
  have len : (four inv childA childB).length = 46 := by cases inv <;> rfl
  apply step.weaken
  rw [len]
  unfold Node.Fits at h
  omega

end OwfCommit.RewindCompilerChildren
