import OwfCommit.Circuits.Turing.TMExamples
import OwfCommit.Circuits.Turing.TMReverseSingle
import OwfCommit.Circuits.Turing.TMReverseEquivalent

/-! Small exhaustive execution regressions. The general result is `Generator.correct`. -/
namespace CircuitExecution
open OwfCommit.UniformWordMachine (Result)
open OwfCommit.CircuitTM
open OwfCommit.CircuitTM.Examples

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).flatMap fun w => [false :: w, true :: w]

def inputs := (List.range 5).flatMap words
def sizes := List.range 9
def tables : List Generator := [copy,revisit,literal [true,false,false],{ copy with coefficient := 0 }]
def clocks (g : Generator) (n : Nat) : List Nat :=
  let lo := 9 * g.fuel n - 6
  List.range' lo (9 * g.fuel n + 2 - lo + 1)

def casesChecked := tables.length * sizes.length * inputs.length
def timedChecks := ((tables.flatMap fun g => sizes.map fun n => (clocks g n).length).sum) * inputs.length

def accepts (g : Generator) (n : Nat) (w : List Bool) : Bool :=
  let expected := g.run n w
  let guardFuel := (g.reader.coefficient + 1) * (n+1)^g.reader.degree - 1
  (g.compile.run n w).map Result.output == expected &&
    (g.reader.program.run guardFuel w).map Result.output == expected &&
    g.run n (w.take (g.fuel n)) == expected &&
    (clocks g n).all (fun k => (g.compile.program.run k w).map Result.output == expected)

#guard casesChecked == 1116
#guard timedChecks == 8370
#guard tables.all (fun g => sizes.all (fun n => inputs.all (accepts g n)))
#guard (literal []).run 0 [] == some []
#guard copy.run 0 [false] == none
#guard revisit.run 5 [true,false] == none
#guard revisit.run 6 [true,false] == some [true,false,false,true,true]

example (g : Generator) (n : Nat) (w : List Bool) :
    (g.compile.run n w).map Result.output = g.run n w := g.correct n w

end CircuitExecution

/- A stack machine with both successful and unsuccessful branch paths.
Check both simulations at the exact clock boundary, including partial
output followed by rejection or timeout. -/
namespace PhysicalExecution

open OwfCommit.CircuitTMReverse
open OwfCommit.UniformWordMachine (Program Result copyProgram)
open OwfCommit.StackProgramLower (init)

def pathProgram : Program :=
  ⟨1,6,#v[.push 1 true 1, .pop 1 6 6 2, .jump 3, .emit false 4,
    .pop 1 5 6 6, .emit true 6, .halt]⟩

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => [[]] ++ (words n).map (false :: ·) ++ (words n).map (true :: ·)

def probe (P : Program) (w : Word) (k : ℕ) : Bool :=
  let o := (P.run k w).map Result.output
  let r := resultAt k (P.run k w)
  let plain := compile P
  let timed := clocked P
  let marked := withBudget P
  (plain.run (2*k) (plain.single w) == (P.run k w).map realized) &&
  (timed.run (2*k+1) (input P k w) == some r) &&
  (marked.run (3*k+2) (marked.single (packet k w)) == some ⟨o,r.steps+k+1⟩)

#guard (words 3).length * 2 * 11 == 330
#guard [copyProgram,pathProgram].all fun p =>
  (words 3).all fun w => (List.range 11).all (probe p w)

namespace Roundtrip

def ord : Back.Traversal (Fin 1) := ⟨[0],by simp,fun i => by fin_cases i; simp⟩

def probe (w : Word) (k : ℕ) : Bool :=
  let tm := compile copyProgram
  let plan := Back.script ord tm
  let simulated := Back.execute plan (Back.stride ord * (2*k))
    (some (Back.pc plan tm.initial)) (init (tm.input,0) w)
  simulated == (copyProgram.run k w).map Result.output

def tests : List Word := [[],[true],[false],[true,false],[false,false],[true,true],[true,false,true]]
#guard tests.length * 10 == 70
#guard tests.all fun w => (List.range 10).all (probe w)

end Roundtrip

namespace Multi

def ord : Back.Traversal Bool := ⟨[false,true],by simp,fun i => by cases i <;> simp⟩

def twotape : TM Bool (Fin 3) where
  tracks := inferInstance
  states := inferInstance
  eqTrack := inferInstance
  input := false
  initial := 0
  table q v := match q.val with
    | 0 => match v false with
      | none => .halt true
      | some b => .move 1 (fun i => if i then some b else none)
          (fun i => if i then .left else .right) (some b)
    | 1 => .move 2 v (fun i => if i then .right else .stay) none
    | _ => if v true == some false then .halt false
      else .move 0 (fun i => if i then none else v false) (fun _ => .stay) none

def probe (w : Word) (k : ℕ) : Bool :=
  let plan := Back.script ord twotape
  let simulated := Back.execute plan (Back.stride ord * k)
    (some (Back.pc plan twotape.initial)) (init (twotape.input,0) w)
  simulated == (twotape.run k (twotape.single w)).bind Halt.output

def tests : List Word :=
  [[],[true],[false],[true,false],[false,false],[true,true],[true,true,true],[true,true,false]]
#guard tests.length * 12 == 96
#guard tests.all fun w => (List.range 12).all (probe w)

end Multi
end PhysicalExecution
