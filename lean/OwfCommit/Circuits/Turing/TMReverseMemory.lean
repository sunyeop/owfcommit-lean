import OwfCommit.Circuits.Turing.TMReverseCell
import OwfCommit.Circuits.Turing.TMReversePlan

/-! The three stacks of a tape contain the raw input tail and the
two lists of visited cells. Reads take four instructions, even for a
blank beyond the represented cells. All writes take four instructions. -/
namespace OwfCommit.CircuitTMReverse.Back

open StackProgramCode (Bank)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev Slots (T : Type) := T × Fin 3

def bits : List Symbol → Word
  | [] => []
  | b::w => b.isSome :: b.getD false :: bits w

def triple (w l r : Word) (a : Fin 3) : Word :=
  if a = 0 then w else if a = 1 then l else r

def image (x : Cells) := triple x.raw (bits x.left) (bits x.right)

variable {T Q : Type} {n : ℕ}

def mem (d : T → Cells) : Bank (Slots T) := fun a => image (d a.1) a.2

variable [DecidableEq T]

def focus (d : T → Cells) (i : T) (w l r : Word) : Bank (Slots T) :=
  fun a => if a.1 = i then triple w l r a.2 else mem d a

variable (d : T → Cells) (i : T) (w l r b : Word)

theorem focus_image (x : Cells) :
    mem (Function.update d i x) = focus d i x.raw (bits x.left) (bits x.right) := by
  funext a
  by_cases h : a.1 = i <;> simp [mem,image,focus,h]

theorem focus_self : mem d = focus d i (d i).raw (bits (d i).left) (bits (d i).right) := by
  rw [← focus_image,Function.update_eq_self]

@[simp] theorem focus_raw : focus d i w l r (i,0) = w := by simp [focus,triple]
@[simp] theorem focus_left : focus d i w l r (i,1) = l := by simp [focus,triple]
@[simp] theorem focus_right : focus d i w l r (i,2) = r := by simp [focus,triple]

@[simp] theorem write_raw : Function.update (focus d i w l r) (i,0) b = focus d i b l r := by
  funext ⟨j,a⟩
  by_cases e : j = i <;> fin_cases a <;> simp [focus,triple,e]

@[simp] theorem write_left : Function.update (focus d i w l r) (i,1) b = focus d i w b r := by
  funext ⟨j,a⟩
  by_cases e : j = i <;> fin_cases a <;> simp [focus,triple,e]

@[simp] theorem write_right : Function.update (focus d i w l r) (i,2) b = focus d i w l b := by
  funext ⟨j,a⟩
  by_cases e : j = i <;> fin_cases a <;> simp [focus,triple,e]

def parse (a b : Symbol) : Symbol := if a.getD false then b else none

@[simp] theorem parse_bits (s : Symbol) : parse (some s.isSome) (some (s.getD false)) = s := by
  cases s <;> rfl

def fetch (k : Pair → Plan (Slots T) Q n) : Plan (Slots T) Q (n+4) :=
  read (i,1) fun a => read (i,1) fun b =>
  read (i,2) fun c =>
    match c with
    | none => read (i,0) fun v => k (parse a b,v)
    | some tag => read (i,2) fun v => k (parse a b,parse (some tag) v)

def pushCell (a : Fin 3) (s : Symbol) (p : Plan (Slots T) Q n) : Plan (Slots T) Q (n+2) :=
  put (i,a) (s.getD false) (put (i,a) s.isSome p)

def restore (left write : Symbol) (m : Motion) (p : Plan (Slots T) Q n) :
    Plan (Slots T) Q (n+4) :=
  match m with
  | .left => pushCell i 2 write (pushCell i 2 left p)
  | .stay => pushCell i 1 left (pushCell i 2 write p)
  | .right => pushCell i 1 left (pushCell i 1 write p)

theorem fetch_play (k : Pair → Plan (Slots T) Q n) :
    play (fetch i k) (mem d) =
      play (k (d i).seen) (mem (Function.update d i (d i).rest)) := by
  rw [focus_self d i,focus_image]
  rcases d i with ⟨_ | ⟨s,x⟩,_ | ⟨t,y⟩,_ | ⟨u,z⟩⟩ <;>
    simp [fetch,play_read,bits,Cells.seen,Cells.rest] <;> rfl

theorem restore_play (left write : Symbol) (m : Motion) (p : Plan (Slots T) Q n) :
    play (restore i left write m p) (mem d) =
      play p (mem (Function.update d i ((d i).fill left write m))) := by
  rw [focus_self d i,focus_image]
  cases m <;> simp [restore,pushCell,play_put,Cells.fill,bits]

end OwfCommit.CircuitTMReverse.Back
