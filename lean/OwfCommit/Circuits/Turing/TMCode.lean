import OwfCommit.Circuits.Turing.TMBase
import OwfCommit.Machines.StackPrograms.Lower

/-!
# Constant-time simulation of a Turing transition

Stack 0 holds the untouched input suffix. Stacks 1 and 2 hold, respectively,
the cells to the left of the head and the cells starting at the head,
nearest first. Rewritten cells use two bits, including a presence bit so
that a blank is different from either Boolean. A pop from an exhausted
right stack falls through to the original input. In particular, the
compiler does not spend time proportional to an uninspected input suffix.

A nonhalting transition takes nine instructions. The two initial reads
dispatch straight to the halt instruction for a missing transition.
All other cases follow the same schedule, with jumps in unused slots.
The program counter is numbered explicitly by products of finite sets.
-/
namespace OwfCommit.CircuitTM

open UniformWordMachine StackProgramCode

namespace Lower

abbrev Stack := Fin 3
abbrev State (G : Generator) := Fin (G.states+1)
abbrev PC (G : Generator) := Fin 9 × State G × Symbol × Symbol

variable (G : Generator)

def entry (q : State G) : PC G := (0,q,none,none)

def dispatch (q : State G) (x : Symbol) : Option (PC G) :=
  (G.table q x).map fun _ => (2,q,x,none)

def side : Direction → Stack
  | .right => 1
  | _ => 2

/-- A write pushes the value first and the tag last. Moving left also
transfers the adjacent left-hand cell to the top of stack 2. -/
def execute (i : Fin 9) (q : State G) (x y : Symbol) (a : Action (State G)) :
    Op Stack (Option (PC G)) :=
  match i.val with
  | 2 => match a.emit with
    | some b => .out b (some (3,q,x,none))
    | none => .go (some (3,q,x,none))
  | 3 => .put (side a.move) (a.write.getD false) (some (4,q,x,none))
  | 4 => .put (side a.move) a.write.isSome (some (5,q,x,none))
  | 5 => match a.move with
    | .left => .read 1 (fun tag => some (6,q,x,tag))
    | _ => .go (some (6,q,x,none))
  | 6 => match a.move with
    | .left => .read 1 (fun b => some (7,q,x,if y.getD false then b else none))
    | _ => .go (some (7,q,x,none))
  | 7 => match a.move with
    | .left => .put 2 (y.getD false) (some (8,q,x,y))
    | _ => .go (some (8,q,x,none))
  | _ => match a.move with
    | .left => .put 2 y.isSome (some (entry G a.next))
    | _ => .go (some (entry G a.next))

def micro (pc : PC G) : Op Stack (Option (PC G)) :=
  let (i,q,x,y) := pc
  match i.val with
  | 0 => .read 2 fun tag => some (1,q,tag,none)
  | 1 => match x with
    | none => .read 0 (dispatch G q)
    | some tag => .read 2 fun b => dispatch G q (if tag then b else none)
  | _ => match G.table q x with
    | none => .go none
    | some a => execute G i q x y a

def block : Block Stack where
  PC := PC G
  finite := inferInstance
  entry := entry G 0
  table := micro G

def symbolNumber : Symbol ≃ Fin 3 :=
  (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm

abbrev slots : ℕ := 9 * ((G.states+1) * (3 * 3))

def number : PC G ≃ Fin (slots G) :=
  (Equiv.prodCongr (Equiv.refl (Fin 9))
    ((Equiv.prodCongr (Equiv.refl (State G))
      ((Equiv.prodCongr symbolNumber symbolNumber).trans finProdFinEquiv)).trans
        finProdFinEquiv)).trans finProdFinEquiv

def labels : Option (block G).PC ≃ Fin (slots G + 1) :=
  let e := (Equiv.optionCongr (number G)).trans (finSuccEquiv _).symm
  e.trans (Equiv.swap (e (some (entry G 0))) 0)

theorem start_label : labels G (some (block G).entry) = 0 := by
  let e := (Equiv.optionCongr (number G)).trans (finSuccEquiv _).symm
  exact Equiv.swap_apply_left (e (some (entry G 0))) 0

def program : Program :=
  StackProgramLower.compiled (block G) (Equiv.refl (Fin 3)) (labels G)

end Lower

namespace Generator

variable (G : Generator)

def compile : Machine :=
  ⟨Lower.program G,9*G.coefficient,G.degree⟩

/-- The observer wrapper increases the coefficient by one, then consumes
one step. A zero clock remains zero even after this convention. -/
def reader : Machine :=
  ⟨Lower.program G,9*G.coefficient - 1,if G.coefficient = 0 then 0 else G.degree⟩

theorem compile_fuel (n : ℕ) : G.compile.fuel n = 9 * G.fuel n := by
  simp [compile,Machine.fuel,fuel,Nat.mul_assoc]

theorem reader_fuel (n : ℕ) :
    (G.reader.coefficient+1)*(n+1)^G.reader.degree - 1 = 9 * G.fuel n - 1 := by
  by_cases h : G.coefficient = 0
  · simp [reader,h,fuel]
  · have pos : 1 ≤ 9 * G.coefficient := by omega
    simp [reader,h,fuel,Nat.sub_add_cancel pos,Nat.mul_assoc]

end Generator
end OwfCommit.CircuitTM
