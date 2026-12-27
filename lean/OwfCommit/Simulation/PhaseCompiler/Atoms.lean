import OwfCommit.Simulation.PhaseCompiler.Bank

/-! Finite bit and unary templates for emitting gates and stacking frames. -/
namespace OwfCommit.RewindCompilerAtoms

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

inductive Atom where
  | bit (b : Bool)
  | digits (r : Reg)

def bits (v : Values) : Atom → Word
  | .bit b => [b]
  | .digits r => ones (v r)

def expand (v : Values) (xs : List Atom) := xs.flatMap (bits v)

def liftAtom : Atom → Code
  | .bit b => put .jobs b
  | .digits r => copy (.reg r) .aux .jobs

def writeAtom : Atom → Code
  | .bit b => out Cell b
  | .digits r => display (.reg r) .aux

def push : List Atom → Code
  | [] => idle Cell
  | a :: tail => push tail ▷ₛ liftAtom a

def write : List Atom → Code
  | [] => idle Cell
  | a :: tail => writeAtom a ▷ₛ write tail

variable {v : Values} {q : ℕ} (h : Bounded v q) (u w : Word)

include h in
theorem lift_run (a : Atom) :
    Runs (liftAtom a) (bank v u w) (bank v u (bits v a ++ w)) [] (5*q+2) := by
  cases a with
  | bit b =>
    rw [← bank_jobs v u w (bits v (.bit b) ++ w)]
    exact (put_run (bank v u w) .jobs b).weaken (t := 5*q+2) (by omega)
  | digits r =>
    have m := copy_run (s := Cell.reg r) (a := .aux) (b := .jobs)
      (σ := bank v u w) (n := v r) (by simp) (by simp) (by simp) rfl rfl
    rw [bank_jobs] at m
    exact m.weaken (by have := h r; omega)

include h in
theorem write_atom (a : Atom) :
    Runs (writeAtom a) (bank v u w) (bank v u w) (bits v a) (5*q+2) := by
  cases a with
  | bit b => exact (out_run _ _).weaken (by omega)
  | digits r =>
    exact (display_run (s := Cell.reg r) (a := .aux) (σ := bank v u w) (n := v r)
      (by simp) rfl rfl).weaken (by have := h r; omega)

include h in
theorem push_run (xs : List Atom) :
    Runs (push xs) (bank v u w) (bank v u (expand v xs ++ w)) [] (xs.length*(5*q+2)+1) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact idle_run (bank v u w)
  | cons a xs ih =>
    have r := ih.thenDo (lift_run h u (expand v xs ++ w) a)
    simpa only [push,expand,List.flatMap_cons,List.append_assoc,List.nil_append,List.length_cons,
      Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

include h in
theorem write_run (xs : List Atom) :
    Runs (write xs) (bank v u w) (bank v u w) (expand v xs) (xs.length*(5*q+2)+1) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact idle_run (bank v u w)
  | cons a xs ih =>
    have r := (write_atom h u w a).thenDo ih
    simpa only [write,expand,List.flatMap_cons,List.length_cons,Nat.succ_mul,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

theorem expand_append (v : Values) (xs ys : List Atom) :
    expand v (xs++ys) = expand v xs ++ expand v ys := List.flatMap_append

theorem unary_ones (n : ℕ) : unary n = ones n ++ [false] := rfl

end OwfCommit.RewindCompilerAtoms
