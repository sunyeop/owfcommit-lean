import OwfCommit.Simulation.PhaseCompiler.Walk

/-! Initialize a pending work list for a nonempty workspace. -/
namespace OwfCommit.RewindCompilerLaunch

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
open RewindCompilerChildren RewindCompilerBody
open RewindCompilerWalk
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def initial : List Atom :=
  [.bit true, .bit true, .bit true, .digits .p, .bit false,
    .bit true, .bit true, .bit true, .digits .p, .bit false,
    .digits .t, .bit false, .bit false, .bit true, .bit false]

def launch : Code := guardDec .t (idle Cell) (push initial ▷ₛ inc .t)

def toggle (inv : Bool) : Code := launch ▷ₛ walk inv

theorem base_bound {p t q : ℕ} (hp : p ≤ q) (ht : t ≤ q) : Bounded (base p t) q := by
  intro r
  cases r <;> simp [base,hp,ht]

theorem base_t (p t n : ℕ) : upd (base p t) .t n = base p n := by
  funext i
  cases i <;> rfl

theorem initial_bits (p n : ℕ) :
    expand (base p n) initial = frame (root p (n+1)) := by
  simp [expand,initial,base,bits,root,frame,fields,unary_ones,cons_ones,List.append_assoc]

theorem launch_run (p t : ℕ) (h : 0 < t) (u : Word) :
    Runs launch (bank (base p t) u [])
      (bank (base p t) u (frame (root p t))) [] (75*(p+t+2)+33) := by
  cases t with
  | zero => omega
  | succ n =>
    have push0 := push_run (base_bound (by omega : p ≤ p+(n+1)+2) (by omega : n ≤ p+(n+1)+2))
      u [] initial
    rw [initial_bits,List.append_nil,show initial.length = 15 from rfl] at push0
    have step := push0.thenDo (inc_run _ _ _ .t)
    rw [base_t] at step
    apply on_succ (n := n) rfl
    rw [base_t]
    exact step.weaken (by omega)

theorem toggle_run (p t : ℕ) (h : 0 < t) (inv : Bool) (u : Word) :
    Runs (toggle inv) (bank (base p t) u []) (bank (base p t) u [])
      (traceBits inv (root p t).gates)
      (75*(p+t+2)+33+(2*(t+1)^3 * perNode (p+t+2) + 1)) :=
  (launch_run p t h u).thenDo (root_run p t h inv u)

end OwfCommit.RewindCompilerLaunch
