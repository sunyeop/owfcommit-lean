import OwfCommit.Simulation.PhaseCompiler.Sweep

/-! Initialize both counting loops and restore the empty counters at exit. -/
namespace OwfCommit.RewindCompilerFlips

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
open RewindCompilerChildren RewindCompilerBody
open RewindCompilerWalk
open RewindCompilerLaunch RewindCompilerSweep
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def add (fromReg into : Reg) : Code := copy (.reg fromReg) .aux (.reg into)

theorem add_run (v : Values) (u : Word) {s d : Reg} (ne : s ≠ d) :
    Runs (add s d) (bank v u []) (bank (upd v d (v s + v d)) u []) [] (5*v s+2) := by
  have m := copy_run (s := Cell.reg s) (a := .aux) (b := .reg d)
    (σ := bank v u []) (n := v s) (by simp) (by simp [ne]) (by simp) rfl rfl
  rw [← bank_reg,ones_add]
  exact m

def home : Code :=
  ((add .t .iter ▷ₛ add .p .start) ▷ₛ inc .start) ▷ₛ inc .start

theorem home_run (p t : ℕ) (u : Word) :
    Runs home (bank (base p t) u []) (bank (cursor p t (p+2) t) u []) [] (5*t+2+(5*p+2)+1+1) := by
  let v := base p t
  let a := upd v .iter t
  let b := upd a .start p
  let c := upd b .start (p+1)
  have run := (((add_run v u (by decide : Reg.t ≠ Reg.iter)).thenDo
    (add_run a u (by decide : Reg.p ≠ Reg.start))).thenDo (inc_run b u [] .start)).thenDo
      (inc_run c u [] .start)
  have eq : upd c .start (c .start+1) = cursor p t (p+2) t := by
    funext i
    cases i <;> rfl
  rwa [eq] at run

theorem end_run (p t : ℕ) (u : Word) :
    Runs (add .t .start) (bank (cursor p t (p+2) t) u [])
      (bank (cursor p t (p+2+t) t) u []) [] (5*t+2) := by
  have go := add_run (cursor p t (p+2) t) u (by decide : Reg.t ≠ Reg.start)
  rw [shift_addr,show cursor p t (p+2) t .t + cursor p t (p+2) t .start = p+2+t
    from Nat.add_comm t (p+2)] at go
  exact go

theorem done_run (p t a : ℕ) (u : Word) :
    Runs (reset .start) (bank (cursor p t a 0) u []) (bank (base p t) u []) [] (2*a+1) := by
  have go := reset_run (cursor p t a 0) u [] .start
  have eq : upd (cursor p t a 0) .start 0 = base p t := by
    funext i
    cases i <;> rfl
  rwa [eq] at go

def flips (inv : Bool) : Code :=
  home ▷ₛ (if inv then add .t .start ▷ₛ sweep true else sweep false) ▷ₛ reset .start

def flipCost (q t : ℕ) := 12*q+10 + t*(35*q+17)

theorem flips_run (p t : ℕ) (inv : Bool) (u : Word) :
    Runs (flips inv) (bank (base p t) u []) (bank (base p t) u [])
      (traceBits inv (flipRange (p+2) t)) (flipCost (p+t+2) t) := by
  have hp : p ≤ p+t+2 := by omega
  have ht : t ≤ p+t+2 := by omega
  have ha : p+2+t ≤ p+t+2 := by omega
  cases inv
  · have run := (home_run p t u).thenDo
      ((rising hp ht ha u).thenDo (done_run p t (p+2+t) u))
    rw [List.nil_append,List.append_nil] at run
    exact run.weaken (by unfold flipCost; omega)
  · have run := (home_run p t u).thenDo
      (((end_run p t u).thenDo (falling hp ht ha u)).thenDo (done_run p t (p+2) u))
    rw [List.nil_append,List.nil_append,List.append_nil] at run
    exact run.weaken (by unfold flipCost; omega)

end OwfCommit.RewindCompilerFlips
