import OwfCommit.Simulation.PhaseCompiler.Launch

/-! Address the consecutive workspace qubits in both directions. -/
namespace OwfCommit.RewindCompilerSweep

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
open RewindCompilerChildren RewindCompilerBody
open RewindCompilerWalk
open RewindCompilerLaunch
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def cursor (p t a n : ℕ) : Values
  | .p => p
  | .t => t
  | .start => a
  | .iter => n
  | _ => 0

def xBits (inv : Bool) : List Atom :=
  [.bit true, .bit false, .bit true, .bit false, .bit inv, .digits .start, .bit false]

def up : Code := write (xBits false) ▷ₛ inc .start

def down : Code := guardDec .start (idle Cell) (write (xBits true))

def sweep (inv : Bool) : Code := unaryLoop (.reg .iter) (if inv then down else up)

theorem logX {p t a n q : ℕ} (hp : p ≤ q) (ht : t ≤ q) (ha : a ≤ q) (hn : n ≤ q)
    (inv : Bool) (u : Word) :
    Runs (write (xBits inv)) (bank (cursor p t a n) u []) (bank (cursor p t a n) u [])
      (packet inv (.x a)) (35*q+15) := by
  have b : Bounded (cursor p t a n) q := by
    intro i
    cases i <;> simp [cursor,hp,ht,ha,hn]
  have eq : expand (cursor p t a n) (xBits inv) = packet inv (.x a) := by
    change _ = true :: false :: true :: false :: inv :: (unary a ++ [])
    simp [expand,xBits,bits,cursor,unary_ones]
  have r := write_run b u [] (xBits inv)
  rw [eq,show (xBits inv).length = 7 from rfl] at r
  exact r.weaken (by omega)

theorem shift_addr (p t a n b : ℕ) :
    upd (cursor p t a n) .start b = cursor p t b n := by
  funext i
  cases i <;> rfl

theorem cursorPop (p t a n : ℕ) (u : Word) :
    Function.update (bank (cursor p t a (n+1)) u []) (.reg .iter) (ones n) =
      bank (cursor p t a n) u [] := by
  have eq : upd (cursor p t a (n+1)) .iter n = cursor p t a n := by
    funext i
    cases i <;> rfl
  exact (bank_reg ..).trans (congrArg (fun v => bank v u []) eq)

theorem up_run {p t a n q : ℕ} (hp : p ≤ q) (ht : t ≤ q) (ha : a ≤ q) (hn : n ≤ q) (u : Word) :
    Runs up (bank (cursor p t a n) u []) (bank (cursor p t (a+1) n) u [])
      (packet false (.x a)) (35*q+16) := by
  have r := (logX hp ht ha hn false u).thenDo (inc_run _ _ _ .start)
  rwa [shift_addr,List.append_nil] at r

theorem down_run {p t a n q : ℕ} (hp : p ≤ q) (ht : t ≤ q) (ha : a ≤ q) (hn : n ≤ q) (u : Word) :
    Runs down (bank (cursor p t (a+1) n) u []) (bank (cursor p t a n) u [])
      (packet true (.x a)) (35*q+16) := by
  apply on_succ (n := a) rfl
  rw [shift_addr]
  exact logX hp ht ha hn true u

theorem flips_first (a n : ℕ) :
    flipRange a (n+1) = [Raw.x a] ++ flipRange (a+1) n := by
  simp [flipRange,List.range'_succ]

theorem flips_last (a n : ℕ) :
    flipRange a (n+1) = flipRange a n ++ [Raw.x (a+n)] := by
  have r := List.range'_append (s := a) (step := 1) (m := n) (n := 1)
  unfold flipRange
  rw [← r,List.map_append,Nat.one_mul]
  rfl

variable {p t a n q : ℕ} (hp : p ≤ q) (ht : t ≤ q)

include hp ht in
theorem rising (ha : a+n ≤ q) (u : Word) :
    Runs (sweep false) (bank (cursor p t a n) u []) (bank (cursor p t (a+n) 0) u [])
      (traceBits false (flipRange a n)) (n*(35*q+17)+1) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.zero_mul]
    exact repeat_empty rfl
  | succ n ih =>
    have first := up_run hp ht (by omega : a ≤ q) (by omega : n ≤ q) u
    rw [← cursorPop p t a n u] at first
    have rest := ih (by omega : a+1+n ≤ q)
    rw [show a+1+n = a+(n+1) by omega] at rest
    rw [flips_first,append_fwd,single,
      show (n+1)*(35*q+17)+1 = (35*q+16)+(n*(35*q+17)+1)+1 by ring]
    exact unary_more (a := ones n) (B := up) rfl first rest

include hp ht in
theorem falling (ha : a+n ≤ q) (u : Word) :
    Runs (sweep true) (bank (cursor p t (a+n) n) u []) (bank (cursor p t a 0) u [])
      (traceBits true (flipRange a n)) (n*(35*q+17)+1) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact repeat_empty rfl
  | succ n ih =>
    have first := down_run hp ht (by omega : a+n ≤ q) (by omega : n ≤ q) u
    rw [← cursorPop p t (a+n+1) n u] at first
    have rest := ih (by omega)
    rw [flips_last,append_rev,single,
      show (n+1)*(35*q+17)+1 = (35*q+16)+(n*(35*q+17)+1)+1 by ring]
    exact unary_more (a := ones n) (B := down) rfl first rest

end OwfCommit.RewindCompilerSweep
