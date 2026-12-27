import OwfCommit.CircuitTheorems

/-!
# Reusing one printed call and reading both measurement formats
-/
namespace OwfCommit.ReadoutFormatsChecks

open PrintedCircuit.Static.Window
open AdaptiveSender (Input limit)
open CircuitDefer (blank)
open PrintedCircuit.Static (Panel)
open CircuitModel (machine)
open CircuitContinuation (Equivalent)
open SharedOpeningProgram (Hardware)
open CircuitStandard (Width)
open ClassicalInteraction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 390000

private def short : Input 0 0 := ⟨1,[true],by decide⟩
private def full : Input 0 0 := ⟨1,[false,true],by decide⟩

#guard word short == [true,false,true,false,true,true,true]
#guard word full == [true,false,true,true,false,false,true]
#guard (word full).length == capacity 0 0 1
#guard Mode.bit.test [true,true,false]
#guard !Mode.bit.test [true,false,true]
#guard Mode.graph.test [false,true,true]
#guard !Mode.graph.test [true,true,false]
#guard Mode.graph.prefix 2 3 [true,false,false,true] == [true]
#guard Mode.bit.bytes 0 == 7
#guard Mode.bit.bytes 3 == 13
#guard List.ofFn (Mode.graph.value 2 3 [true,false,false,true]) == [false,false,true]
#guard List.ofFn (Mode.graph.value 2 2 [false,false,true,true]) == [false,false]
#guard List.ofFn (Mode.graph.value 0 2 [true,true]) == [false,false]

example (f : Mode) {m : ℕ} (w : Message) (h : Bits m) (L : ℕ) :
    (w ++ f.code h).length = w.length + f.bytes m ∧
      f.prefix L m (w ++ f.code h) = w.take L := by
  rw [List.length_append,f.length]
  exact ⟨rfl,f.prefix_code L w h⟩

example (f : Mode) {m : ℕ} (w : Message) (h : Bits m) {L : ℕ} (below : w.length < L) :
    f.value L m (w ++ f.code h) = h := by
  rw [f.value_code,List.take_of_length_le below.le,ite_eq_left below]

example (f : Mode) {m : ℕ} (w : Message) (h : Bits m) {L : ℕ} (above : L ≤ w.length) :
    f.value L m (w ++ f.code h) = blank m := by
  rw [f.value_code,List.length_take,min_eq_left above,ite_eq_right (Nat.lt_irrefl _)]

variable {q : ℕ → ℕ} (B : Box q) (N : Hardware)

example (W : Width q) (f : Mode) : ∃ A : Box q, A.Realizes N f :=
  realize N f W

example (p : B.Realizes N .bit) (n : ℕ) (w : Message) :
    Equivalent ((machine N).sendOn n w ((machine N).select n (2^q n) w))
      (B.move (B.clip n w)) :=
  p.send_joint n w

example (p : B.Realizes N .bit) (n : ℕ) (w : Message) (b : Bool) {r : ℕ}
    (ρ : JointOperator (2^q n) r) :
    ((machine N).readOn n w ((machine N).select n (2^q n) w)).branch b ρ =
      (B.two (B.clip n w)).branch b ρ :=
  p.read_joint n w b ρ

example (p : B.Realizes N .graph) (n : ℕ) (w : Message) :
    Equivalent ((machine N).act n (2^q n) w) (B.move (B.clip n w)) :=
  p.graph_joint n w

example (n : ℕ) (w : Message) (f : Mode) (t : f.test w = false) (z : 2 ≤ w.length)
    {K : ℕ} (k : B.window n + f.bytes (B.slots n) ≤ K) (h : Bits (B.extra (B.clip n w))) :
    B.read f n ((w ++ f.code h).take K) = B.answer (B.clip n w) h :=
  B.read_code f n w k t z h

example (G : Panel B.circuit) (n : ℕ) (w : Message) (x : B.Domain) (e : x.n = n)
    (h : Bits (B.extra x)) :
    B.earlyCost (B.clip n w) + B.actual G x h ≤ B.time G n := B.together G n w x e h

end OwfCommit.ReadoutFormatsChecks
