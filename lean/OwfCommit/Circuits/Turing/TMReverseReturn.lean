import OwfCommit.Circuits.Turing.TMReverseScan
import OwfCommit.Circuits.Turing.TMReverseLower

/-!
# The converse simulation for the same multitape model

Each move costs eight elementary stack instructions per tape, plus a
wait, an output slot and a jump or halt. A rejecting halt is simulated
by repeatedly restoring the current cells and revisiting the same
state. This yields exactly the timeout value in the bounded stack model.
-/
namespace OwfCommit.CircuitTMReverse.Back

open StackProgramLower (init)
open UniformWordMachine (Program Result)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {T Q : Type}

structure Selection (T Q : Type) where
  next : Option Q
  write : T → Symbol
  motion : T → Motion
  output : Option Bool

def select (q : Q) (heads : T → Symbol) : Instruction T Q → Selection T Q
  | .halt ok => ⟨if ok then none else some q,heads,fun _ => .stay,none⟩
  | .move p s m b => ⟨some p,s,m,b⟩

def repr (q : Q) (d : T → Cells) : Config T Q := ⟨q,fun i => (d i).tape⟩

def decision (A : TM T Q) (q : Q) (d : T → Cells) : Selection T Q :=
  select q (repr q d).read (A.table q (repr q d).read)

theorem repr_change (p : Q) (d : T → Cells) (s : T → Symbol) (m : T → Motion) :
    repr p (changed d s m) = ⟨p,fun i => update ((d i).tape) (s i) (m i)⟩ := by
  simp [repr,changed]

theorem repr_id (q : Q) (d : T → Cells) :
    repr q (changed d (repr q d).read (fun _ => .stay)) = repr q d := by
  rw [repr_change]
  simp [repr,Config.read]

variable [DecidableEq T] (t : Traversal T) (A : TM T Q)

def perform (v : T → Pair) (a : Selection T Q) : Plan (Slots T) Q (1 + depth t.order) :=
  store t.order v a.write a.motion (emit a.output (finish a.next))

def script (q : Q) : Plan (Slots T) Q (1 + depth t.order + depth t.order + 1) :=
  wait (scan t.order (fun _ => (none,none)) fun v =>
    let h := fun i => (v i).2
    perform t v (select q h (A.table q h)))

def stride : ℕ := 1 + depth t.order + depth t.order + 2

omit [DecidableEq T] in
theorem stride_eq : stride t = 8*t.order.length + 3 := by
  rw [stride,depth_eq]
  omega

theorem script_play (q : Q) (d : T → Cells) :
    play (script t A q) (mem d) =
      let a := decision A q d
      (a.next,mem (changed d a.write a.motion),a.output.toList) := by
  have heads : (fun i => (seen d i).2) = (repr q d).read := by
    funext i
    exact seen_head (d i)
  rw [script,play_wait,scan_all]
  dsimp only [perform]
  rw [heads,store_all,play_emit,play_finish,List.append_nil]
  rfl

theorem run_cycle (k : ℕ) (q : Q) (d : T → Cells) :
    execute (script t A) (stride t*(k+1)) (some (pc (script t A) q)) (mem d) =
      let a := decision A q d
      (resume (script t A) (stride t*k) a.next
        (mem (changed d a.write a.motion))).map (a.output.toList ++ ·) := by
  rw [Nat.mul_succ]
  exact execute_cycle (script t A) (stride t*k) q _ _ _ _ (script_play t A q d)

omit [DecidableEq T] in
theorem reject (k : ℕ) (x : Config T Q) (h : A.table x.state x.read = .halt false) :
    (A.eval k x).bind Halt.output = none := by
  cases k with
  | zero => rfl
  | succ k => rw [TM.eval,TM.step,h]; rfl

theorem simulation (k : ℕ) (q : Q) (d : T → Cells) :
    execute (script t A) (stride t*k) (some (pc (script t A) q)) (mem d) =
      (A.eval k (repr q d)).bind Halt.output := by
  induction k generalizing q d with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [run_cycle,TM.eval,TM.step]
    simp only [decision,show (repr q d).state = q from rfl]
    cases h : A.table q (repr q d).read with
    | halt ok =>
      cases ok with
      | false =>
        simp only [select,Bool.false_eq_true,ite_false,resume,ih,repr_id]
        rw [reject A k (repr q d) h]
        rfl
      | true => rfl
    | move p s m b =>
      simp only [select,resume,ih,repr_change]
      change ((A.eval k ⟨p,fun i => update ((d i).tape) (s i) (m i)⟩).bind Halt.output).map
          (b.toList ++ ·) =
        ((A.eval k ⟨p,fun i => update ((d i).tape) (s i) (m i)⟩).map (Halt.prepend b)).bind
          Halt.output
      cases A.eval k ⟨p,fun i => update ((d i).tape) (s i) (m i)⟩ <;> rfl

end OwfCommit.CircuitTMReverse.Back
