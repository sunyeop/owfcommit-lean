import OwfCommit.Circuits.Turing.TMReverseTape
import OwfCommit.Machines.UniformWordMachine

/-! A finite two-phase controller. The first move positions the write
head for a push. The second writes, pops, jumps or emits. Every other
tape is left unchanged at both moves. -/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Program Result)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev Track (P : Program) := Fin (P.extraStacks+1)
abbrev Label (P : Program) := Fin (P.extraLabels+1)
abbrev Control (P : Program) := Label P × Bool

/-- The controller uses only the finite instruction, the phase bit and
the symbols currently under the heads. -/
def translate {T L : Type} [DecidableEq T] (op : UniformWordMachine.Instruction T L)
    (q : L × Bool) (v : T → Symbol) : Instruction T (L × Bool) :=
  match op,q.2 with
  | .halt,_ => .halt true
  | .push i _ _,false => .move (q.1,true) v (aim i .left) none
  | _,false => .move (q.1,true) v (fun _ => .stay) none
  | .jump next,true => .move (next,false) v (fun _ => .stay) none
  | .emit b next,true => .move (next,false) v (fun _ => .stay) (some b)
  | .push i b next,true =>
    .move (next,false) (fun j => if j = i then some b else v j) (fun _ => .stay) none
  | .pop i empty zero one,true =>
    match v i with
    | none => .move (empty,false) v (fun _ => .stay) none
    | some b => .move ((if b then one else zero),false)
        (fun j => if j = i then none else v j) (aim i .right) none

variable (P : Program)

def compile : TM (Track P) (Control P) where
  tracks := inferInstance
  states := inferInstance
  eqTrack := inferInstance
  input := 0
  initial := (0,false)
  table q := translate (P.table[q.1.val]'q.1.isLt) q

def tapes (a : Vector Word (P.extraStacks+1)) (i : Track P) : Tape :=
  load (a[i.val]'i.isLt)

def embed (x : UniformWordMachine.Config P) : Config (Track P) (Control P) :=
  ⟨(x.label,false),tapes P x.cells⟩

theorem tapes_set (a : Vector Word (P.extraStacks+1)) (i : Track P) (u : Word) :
    tapes P (a.set i.val u i.isLt) = Function.update (tapes P a) i (load u) := by
  funext j
  simp only [tapes,Vector.getElem_set,Fin.val_inj,Function.update_apply]
  by_cases h : i = j <;> simp [h,Ne.symm]

theorem start (w : Word) :
    (compile P).start ((compile P).single w) = embed P (P.start w) := by
  simp only [TM.start,embed,compile,Program.start,TM.single]
  congr 1
  funext i
  simp [tapes]

variable {P} {x y : UniformWordMachine.Config P} {bit : Option Bool}

theorem halt (stop : P.step x = .halt) : (compile P).step (embed P x) = .stop true := by
  have h : P.table[x.label.val]'x.label.isLt = .halt := by
    rw [Program.step] at stop
    split at stop
    · assumption
    · contradiction
    · contradiction
    · split at stop <;> contradiction
    · contradiction
  simp [TM.step,compile,embed,h,translate]

/-- Both physical moves are fixed independently of any time bound. A
nonempty pop advances only the addressed head and erases the old top.
An empty pop leaves that tape unchanged. -/
theorem advance (run : P.step x = .advance y bit) :
    ∃ mid : Config (Track P) (Control P), mid.state.2 = true ∧
      (compile P).step (embed P x) = .next mid none ∧
      (compile P).step mid = .next (embed P y) bit := by
  rw [Program.step] at run
  cases h : P.table[x.label.val]'x.label.isLt with
  | halt => simp [h] at run
  | jump next =>
    rw [h] at run
    cases run
    refine ⟨⟨(x.label,true),tapes P x.cells⟩,rfl,?_,?_⟩ <;>
      simp [TM.step,compile,embed,h,translate,Config.read]
  | emit b next =>
    rw [h] at run
    cases run
    refine ⟨⟨(x.label,true),tapes P x.cells⟩,rfl,?_,?_⟩ <;>
      simp [TM.step,compile,embed,h,translate,Config.read]
  | push i b next =>
    rw [h] at run
    cases run
    let a := tapes P x.cells
    let m := Function.update a i (update (a i) (a i 0) .left)
    refine ⟨⟨(x.label,true),m⟩,rfl,?_,?_⟩
    · simp [TM.step,compile,embed,h,translate,Config.read,move_one,m,a]
    · simp [TM.step,compile,embed,h,translate,Config.read,write_one,tapes_set,m,a]
      exact congrArg (Function.update (tapes P x.cells) i) (push _ b)
  | pop i empty zero one =>
    simp only [h] at run
    cases top : x.cells[i.val]'i.isLt with
    | nil =>
      rw [top] at run
      cases run
      have read : tapes P x.cells i 0 = none := by simp [tapes,top]
      refine ⟨⟨(x.label,true),tapes P x.cells⟩,rfl,?_,?_⟩
      · simp [TM.step,compile,embed,h,translate,Config.read]
      · simp [TM.step,compile,embed,h,translate,Config.read,read]
    | cons b w =>
      rw [top] at run
      cases run
      have read : tapes P x.cells i 0 = some b := by simp [tapes,top]
      refine ⟨⟨(x.label,true),tapes P x.cells⟩,rfl,?_,?_⟩
      · simp [TM.step,compile,embed,h,translate,Config.read]
      · simp [TM.step,compile,embed,h,translate,Config.read,read,one_tape,tapes_set]
        rw [show tapes P x.cells i = load (b::w) by simp [tapes,top],pop]

end OwfCommit.CircuitTMReverse
