import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Option
import OwfCommit.Circuits.Turing.TMReverseTape

/-!
# From Mathlib's Post–Turing machine to a one-track transducer

The alphabet is `Option Bool`, with `none` as the blank. A running
control state `some q` simulates exactly one TM0 instruction per step.
When TM0 stops, the transducer emits the word starting at the current
head. The additional state `none` copies until it sees the first blank.
No bound, input length or end marker is supplied to the transition table.
-/
namespace OwfCommit.UniformTuringMachine

open CircuitTMReverse (Word Symbol Motion Instruction Config TM load update move_old)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def word (w : Word) : ListBlank Symbol := ListBlank.mk (w.map some)

theorem word_nth (w : Word) (n : ℕ) : (word w).nth n = w[n]? := by
  rw [word,ListBlank.nth_mk]
  by_cases h : n < w.length
  · rw [List.getI_eq_getElem _ (by simpa using h),List.getElem_map,List.getElem?_eq_getElem h]
  · rw [List.getI_eq_default _ (by simpa using Nat.le_of_not_lt h),
      List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

theorem initial_tape (w : Word) :
    (Tape.mk₁ (w.map some)).nth = load w := by
  funext i
  cases i with
  | ofNat n =>
    change (Tape.mk' _ (word w)).nth (n : ℤ) = load w n
    rw [Tape.mk'_nth_nat,word_nth]
    simp [load]
  | negSucc n =>
    change (([] : List Symbol).getI n) = load w (.negSucc n)
    rw [List.getI_eq_default _ (by simp)]
    simp [load]
    rfl

def motion : Dir → Motion
  | .left => .left
  | .right => .right

theorem move_tape (T : Tape Symbol) (d : Dir) :
    update T.nth T.head (motion d) = (T.move d).nth := by
  rw [← T.nth_zero,move_old]
  funext i
  cases d <;> simp [motion,Motion.shift,sub_eq_add_neg]

theorem write_tape (T : Tape Symbol) (b : Symbol) :
    update T.nth b .stay = (T.write b).nth := by
  funext i
  simp [update,Motion.shift]

variable {Λ : Type} [Inhabited Λ]

def control (M : TM0.Machine Symbol Λ) (q : Option Λ) (s : Unit → Symbol) :
    Instruction Unit (Option Λ) :=
  match q.bind (fun p => M p (s ())) with
  | some (q',.move d) => .move (some q') s (fun _ => motion d) none
  | some (q',.write b) => .move (some q') (fun _ => b) (fun _ => .stay) none
  | none =>
    match s () with
    | some b => .move none s (fun _ => .right) (some b)
    | none => .halt true

def encode (q : Option Λ) (T : Tape Symbol) : Config Unit (Option Λ) :=
  ⟨q,fun _ => T.nth⟩

def running (z : TM0.Cfg Symbol Λ) := encode (some z.q) z.Tape

variable [Fintype Λ] (M : TM0.Machine Symbol Λ)

def compile : TM Unit (Option Λ) where
  tracks := inferInstance
  states := inferInstance
  eqTrack := inferInstance
  input := ()
  initial := some default
  table := control M

theorem start (w : Word) :
    (compile M).start ((compile M).single w) = running (TM0.init (w.map some)) := by
  simp [compile,TM.start,TM.single,running,encode,TM0.init,initial_tape]

theorem step {a z : TM0.Cfg Symbol Λ} (h : TM0.step M a = some z) :
    (compile M).step (running a) = .next (running z) none := by
  obtain ⟨q,T⟩ := a
  obtain ⟨⟨p,s⟩,read,rfl⟩ := Option.map_eq_some_iff.mp h
  change M q T.head = some (p,s) at read
  cases s <;> simp only [compile,TM.step,running,encode,Config.read,control,
    Tape.nth_zero,Option.bind,read,move_tape,write_tape]

theorem copy (w : Word) (L : ListBlank Symbol) (q : Option Λ)
    (stop : q.bind (fun p => M p (word w).head) = none) :
    (compile M).Executes (encode q (Tape.mk' L (word w))) ⟨some w,w.length+1⟩ := by
  induction w generalizing L q with
  | nil =>
    refine TM.Executes.stop (ok := true) ?_
    simp only [TM.step,compile,encode,Config.read,control,Tape.nth_zero,Tape.mk'_head,stop]
    rfl
  | cons b w ih =>
    refine TM.Executes.next (e := some b) ?_ (ih (L.cons (some b)) none rfl)
    have mv := move_tape (Tape.mk' L (word (b::w))) .right
    rw [Tape.move_right_mk'] at mv
    simp only [TM.step,compile,encode,Config.read,control,Tape.nth_zero,Tape.mk'_head,stop]
    change CircuitTMReverse.Event.next
      ⟨none,fun _ : Unit => update (Tape.mk' L (word (b::w))).nth (some b) .right⟩ (some b) = _
    exact congrArg (fun tape => CircuitTMReverse.Event.next
      (⟨none,fun _ => tape⟩ : Config Unit (Option Λ)) (some b)) mv

/-- The left part of the final tape is unrestricted. The output hypothesis
identifies the entire inclusive right side modulo trailing blanks. -/
theorem finish (z : TM0.Cfg Symbol Λ) (out : Word)
    (stop : TM0.step M z = none) (result : z.Tape.right₀ = word out) :
    (compile M).Executes (running z) ⟨some out,out.length+1⟩ := by
  obtain ⟨q,T⟩ := z
  obtain ⟨L,R,rfl⟩ := T.exists_mk'
  change (Tape.mk' L R).right₀ = word out at result
  rw [Tape.mk'_right₀] at result
  subst R
  apply copy
  exact Option.map_eq_none_iff.mp stop

end OwfCommit.UniformTuringMachine
