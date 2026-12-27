import OwfCommit.Machines.StackPrograms.Copy
import OwfCommit.Machines.StackPrograms.Split
import OwfCommit.Circuits.Gates.GateStream

/-! Finite register bank with separate input, work list and scratch stack. -/
namespace OwfCommit.RewindCompilerBank

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

inductive Reg where
  | p | t | head | start | count | target | spare | left | right | iter
  deriving DecidableEq, Fintype

inductive Cell where
  | input | jobs | aux | reg (r : Reg)
  deriving DecidableEq, Fintype

abbrev Values := Reg → ℕ
abbrev Code := Block Cell

def bank (v : Values) (input jobs : Word) : Bank Cell
  | .input => input
  | .jobs => jobs
  | .aux => []
  | .reg r => ones (v r)

def upd (v : Values) (r : Reg) (n : ℕ) : Values := Function.update v r n

@[simp] theorem upd_self (v : Values) (r : Reg) (n : ℕ) : upd v r n r = n :=
  Function.update_self ..
@[simp] theorem upd_other (v : Values) {r s : Reg} (n : ℕ) (h : s ≠ r) : upd v r n s = v s :=
  Function.update_of_ne h _ _

def Bounded (v : Values) (q : ℕ) : Prop := ∀ r, v r ≤ q

variable (v : Values) (u w : Word)

@[simp] theorem bank_input (x : Word) :
    wr (bank v u w) .input x = bank v x w := by
  funext i
  cases i <;> simp [bank]

@[simp] theorem bank_jobs (x : Word) :
    wr (bank v u w) .jobs x = bank v u x := by
  funext i
  cases i <;> simp [bank]

@[simp] theorem bank_reg (r : Reg) (n : ℕ) :
    wr (bank v u w) (.reg r) (ones n) = bank (upd v r n) u w := by
  funext i
  cases i with
  | reg s => by_cases h : s = r <;> simp [bank,h]
  | _ => simp [bank]

theorem bank_nil (r : Reg) : wr (bank v u w) (.reg r) [] = bank (upd v r 0) u w :=
  bank_reg v u w r 0

def inc (r : Reg) : Code := put (.reg r) true
def reset (r : Reg) : Code := clear (.reg r)
def field (r : Reg) : Code := move .jobs (.reg r)
def param (r : Reg) : Code := move .input (.reg r)

theorem inc_run (r : Reg) :
    Runs (inc r) (bank v u w) (bank (upd v r (v r+1)) u w) [] 1 := by
  rw [← bank_reg,cons_ones]
  exact put_run ..

theorem reset_run (r : Reg) :
    Runs (reset r) (bank v u w) (bank (upd v r 0) u w) [] (2*v r+1) := by
  rw [← bank_nil]
  exact erase rfl

theorem field_run (r : Reg) (n : ℕ) (clean : v r = 0) :
    Runs (field r) (bank v u (unary n ++ w)) (bank (upd v r n) u w) [] (2*n+1) := by
  have m := decode (s := Cell.jobs) (a := .reg r) (σ := bank v u (unary n ++ w))
    (n := n) (tail := w) (by simp) (by simp [bank,unary])
  rw [bank_jobs,show bank v u (unary n ++ w) (.reg r) = [] by simp [bank,clean,ones],
    List.append_nil,bank_reg] at m
  exact m

theorem param_run (r : Reg) (n : ℕ) (clean : v r = 0) :
    Runs (param r) (bank v (unary n ++ u) w) (bank (upd v r n) u w) [] (2*n+1) := by
  have m := decode (s := Cell.input) (a := .reg r) (σ := bank v (unary n ++ u) w)
    (n := n) (tail := u) (by simp) (by simp [bank,unary])
  rw [bank_input,show bank v (unary n ++ u) w (.reg r) = [] by simp [bank,clean,ones],
    List.append_nil,bank_reg] at m
  exact m

def guardDec (r : Reg) (empty pos : Code) : Code := test (.reg r) empty empty pos

variable {v u w} {r : Reg} {c d : Code} {z : Word} {τ : Bank Cell} {k : ℕ}

theorem on_zero (h : v r = 0) (p : Runs c (bank v u w) τ z k) :
    Runs (guardDec r c d) (bank v u w) τ z (k+1) := by
  apply branch_empty
  · simp [bank,h,ones]
  · exact p

theorem on_succ {n : ℕ} (h : v r = n + 1)
    (p : Runs d (bank (upd v r n) u w) τ z k) :
    Runs (guardDec r c d) (bank v u w) τ z (k+1) := by
  apply branch_pop (a := ones n) (b := true)
  · simp only [bank,h,cons_ones]
  · rw [← bank_reg] at p
    exact p

theorem drop_job {w' : Word} (p : Runs c (bank v u w) τ z k)
    {υ : Bank Cell} {y : Word} {l : ℕ}
    (rest : Runs (unaryLoop .jobs c) τ υ y l) (eq : w' = true :: w) :
    Runs (unaryLoop .jobs c) (bank v u w') υ (z++y) (k+l+1) := by
  rw [eq]
  apply unary_more (a := w) (τ := τ) rfl _ rest
  rw [← bank_jobs v u (true::w) w] at p
  exact p

end OwfCommit.RewindCompilerBank
