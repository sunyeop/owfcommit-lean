import OwfCommit.Circuits.Printing.Sender

/-!
# Direct Kraus semantics for a native participant

The rows are those of the basis-input unitary. The second factor in
the outcome type has a single inhabitant and carries no measurement
history. The equalities below retain every Kraus row, including zeros.
-/
namespace OwfCommit.PrintedCircuit.Static.Sender

open ClassicalInteraction ProverInstruments Matrix
open FreshAncilla (action complete_results)
open CircuitFreshSender (discard binary)
open CircuitContinuation (Report)
open SharedOpening (decodeReport)
open OutputChannel (Channel)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 2900

variable (A : Sender) (n : ℕ) (w : Message)

theorem complete :
    (∑ i, (A.row n w i)ᴴ * A.row n w i) = 1 := by
  simp only [row_eq]
  exact complete_results (A.install.operations n w) (A.install.ok n w)

def forget : Channel (2^A.data n) (2^A.data n) where
  rank := 2^A.work n w * 2^0
  kraus := A.row n w
  complete := A.complete n w

def move (t : Bits (A.work n w) → Report) : Action Message (2^A.data n) where
  outcomes := 2^A.work n w * 2^0
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => A.row n w i
    complete := by
      simp only [Finset.univ_unique,Finset.sum_singleton]
      exact A.complete n w }
  report := fun i => t (A.label n w i)

def two (t : Bits (A.work n w) → Bool) : Instrument Bool (2^A.data n) where
  rank _ := 2^A.work n w * 2^0
  kraus b i := if t (A.label n w i) = b then A.row n w i else 0
  complete := by
    rw [Fintype.sum_bool,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (A.complete n w)
    intro i _
    cases t (A.label n w i) <;> simp

theorem forget_eq :
    A.forget n w = discard (A.install.operations n w) (A.install.ok n w) := by
  have f := funext (A.row_eq n w)
  simp only [forget,f]
  rfl

theorem move_eq (t : Bits (A.work n w) → Report) :
    A.move n w t = action (A.install.operations n w) (A.install.ok n w) t := by
  simp only [move,row_eq,label_eq]
  rfl

theorem two_eq (t : Bits (A.work n w) → Bool) :
    A.two n w t = binary (A.install.operations n w) (A.install.ok n w) t := by
  simp only [two,row_eq,label_eq]
  rfl

end
end OwfCommit.PrintedCircuit.Static.Sender
