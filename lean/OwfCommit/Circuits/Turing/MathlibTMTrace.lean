import OwfCommit.Circuits.Turing.MathlibTMRun

/-!
# Finite lists around a TM0 head

The nearest left neighbour comes first in `L`. The inclusive right part
`R` starts at the head. Both lists may have explicit trailing blanks.
These proofs describe actual individual Mathlib transitions.
-/
namespace OwfCommit.UniformTuringMachine.Back

open CircuitTMReverse (Symbol Word)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev Row := List Symbol

def bits (w : Word) : Row := w.map some

@[simp] theorem bits_nil : bits [] = [] := rfl
@[simp] theorem bits_cons (b : Bool) (w : Word) : bits (b::w) = some b :: bits w := rfl
@[simp] theorem bits_length (w : Word) : (bits w).length = w.length := List.length_map _
@[simp] theorem bits_append (u v : Word) : bits (u ++ v) = bits u ++ bits v :=
  List.map_append

theorem single_blank : ListBlank.mk ([none] : Row) = ListBlank.mk [] := by
  ext n
  cases n <;> rfl

variable {Q : Type} [Inhabited Q]

def atHead (q : Q) (L R : Row) : TM0.Cfg Symbol Q := ⟨q,Tape.mk₂ L R⟩

def Trace (M : TM0.Machine Symbol Q) (q : Q) (L R : Row)
    (z : Q) (U V : Row) (k : ℕ) : Prop :=
  (advance M)^[k] (some (atHead q L R)) = some (atHead z U V)

namespace Trace

variable {M : TM0.Machine Symbol Q} {p q z : Q}
  {L R U V X Y : Row} {k l : ℕ} {s a : Symbol}

theorem refl : Trace M q L R q L R 0 := rfl

theorem trans (h : Trace M p L R q U V k) (g : Trace M q U V z X Y l) :
    Trace M p L R z X Y (k+l) := by
  unfold Trace at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

theorem first (go : TM0.step M (atHead p L R) = some (atHead q U V))
    (tail : Trace M q U V z X Y k) : Trace M p L R z X Y (k+1) := by
  unfold Trace
  rw [Function.iterate_succ_apply]
  change (advance M)^[k] (TM0.step M (atHead p L R)) = _
  rw [go]
  exact tail

theorem same (go : M p (ListBlank.mk R).head = some (q,.write (ListBlank.mk R).head))
    (tail : Trace M q L R z X Y k) : Trace M p L R z X Y (k+1) := by
  refine first ?_ tail
  change M p (Tape.mk₂ L R).head = some (q,.write (Tape.mk₂ L R).head) at go
  simp only [TM0.step,atHead,go,Option.map_some,Tape.write_self]

theorem left (go : M p (ListBlank.mk R).head = some (q,.move .left))
    (tail : Trace M q L (s::R) z X Y k) : Trace M p (s::L) R z X Y (k+1) := by
  refine first ?_ tail
  change M p (Tape.mk₂ (s::L) R).head = some (q,.move .left) at go
  simp only [TM0.step,atHead,go,Option.map_some]
  rw [Tape.mk₂,Tape.move_left_mk']
  rfl

theorem outside (go : M p (ListBlank.mk R).head = some (q,.move .left))
    (tail : Trace M q [] (none::R) z X Y k) : Trace M p [] R z X Y (k+1) := by
  refine first ?_ tail
  change M p (Tape.mk₂ [] R).head = some (q,.move .left) at go
  simp only [TM0.step,atHead,go,Option.map_some]
  rw [Tape.mk₂,Tape.move_left_mk']
  rfl

theorem right (go : M p s = some (q,.move .right))
    (tail : Trace M q (s::L) R z X Y k) : Trace M p L (s::R) z X Y (k+1) := by
  refine first ?_ tail
  change M p (Tape.mk₂ L (s::R)).head = some (q,.move .right) at go
  simp only [TM0.step,atHead,go,Option.map_some]
  rw [Tape.mk₂,Tape.move_right_mk']
  rfl

theorem home (go : M p none = some (q,.move .right))
    (tail : Trace M q [] R z X Y k) : Trace M p [] (none::R) z X Y (k+1) := by
  refine right go ?_
  unfold Trace at *
  simpa only [atHead,Tape.mk₂,single_blank] using tail

theorem write (go : M p s = some (q,.write a))
    (tail : Trace M q L (a::R) z X Y k) : Trace M p L (s::R) z X Y (k+1) := by
  refine first ?_ tail
  change M p (Tape.mk₂ L (s::R)).head = some (q,.write a) at go
  simp only [TM0.step,atHead,go,Option.map_some]
  rw [Tape.mk₂,Tape.write_mk']
  rfl

theorem extend (go : M p none = some (q,.write a))
    (tail : Trace M q L [a] z X Y k) : Trace M p L [] z X Y (k+1) := by
  refine first ?_ tail
  change M p (Tape.mk₂ L []).head = some (q,.write a) at go
  simp only [TM0.step,atHead,go,Option.map_some]
  rw [Tape.mk₂,Tape.write_mk']
  rfl

end Trace
end OwfCommit.UniformTuringMachine.Back
