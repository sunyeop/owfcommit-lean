import OwfCommit.Circuits.Printing.Box
import OwfCommit.Circuits.Ancillas.SenderPorts

/-!
# Actions from a preprinted circuit and its observation window

The Kraus operators below are entries of the printed circuit on the
public input, with the private input left arbitrary. The sole factor
of size one records the absence of adaptive history bits. The readout
uses the box's window even when the request occupies it completely.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Box

open ClassicalInteraction ProverInstruments Matrix
open FreshAncilla (Simple action complete_results results bits slice)
open CircuitFreshSender (discard binary)
open FiniteGateSet (basis)
open SharedOpening (decodeReport)
open OutputChannel (Channel)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

variable {q : ℕ → ℕ} (B : Box q) (x : B.Domain)

abbrev Outcome := Fin (2^B.extra x * 2^0)

def row (i : B.Outcome x) : Operator (2^q x.n) :=
  B.circuit.K (word x).get (B.room x) (results (B.extra x) 0 i).1

def label (i : B.Outcome x) : Bits (B.extra x) :=
  (basis _).symm (results (B.extra x) 0 i).1

theorem row_eq (i : B.Outcome x) :
    B.row x i = slice (B.call x).body
      (results (B.extra x) 0 i).1 (results (B.extra x) 0 i).2 := by
  rw [row,← B.column,slice,Simple.path_body]
  rfl

theorem label_eq (i : B.Outcome x) :
    B.label x i = bits (results (B.extra x) 0 i).1 (results (B.extra x) 0 i).2 := by
  funext j
  exact (Fin.append_left _ _ j).symm

theorem complete : (∑ i, (B.row x i)ᴴ * B.row x i) = 1 := by
  simp only [row_eq]
  exact complete_results (B.call x).body (B.call x).valid

def forget : Channel (2^q x.n) (2^q x.n) where
  rank := 2^B.extra x * 2^0
  kraus := B.row x
  complete := B.complete x

def move : Action Message (2^q x.n) where
  outcomes := 2^B.extra x * 2^0
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => B.row x i
    complete := by
      simp only [Finset.univ_unique,Finset.sum_singleton]
      exact B.complete x }
  report i := decodeReport (B.answer x (B.label x i))

def two : Instrument Bool (2^q x.n) where
  rank _ := 2^B.extra x * 2^0
  kraus b i := if (B.answer x (B.label x i)).headD false = b then B.row x i else 0
  complete := by
    rw [Fintype.sum_bool,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (B.complete x)
    intro i _
    cases (B.answer x (B.label x i)).headD false <;> simp

theorem forget_eq :
    B.forget x = discard (B.call x).body (B.call x).valid := by
  have f := funext (B.row_eq x)
  simp only [forget,f]
  rfl

theorem move_eq :
    B.move x = action (B.call x).body (B.call x).valid
      (fun h => decodeReport (B.answer x h)) := by
  simp only [move,row_eq,label_eq]
  rfl

theorem two_eq :
    B.two x = binary (B.call x).body (B.call x).valid
      (fun h => (B.answer x h).headD false) := by
  simp only [two,row_eq,label_eq]
  rfl

/-- On an individual printed row, both the output label and the
subnormalized state keep the original basis index. -/
theorem row_outcome (i : Fin (2^B.extra x)) :
    B.row x ((B.call x).outcome i) = B.circuit.K (word x).get (B.room x) i := by
  change B.circuit.K (word x).get (B.room x)
    (results (B.extra x) 0 ((results (B.extra x) 0).symm (i,CircuitDefer.blank 0))).1 = _
  rw [Equiv.apply_symm_apply]

theorem label_outcome (i : Fin (2^B.extra x)) :
    B.label x ((B.call x).outcome i) = (basis _).symm i := by
  change (basis _).symm
    (results (B.extra x) 0 ((results (B.extra x) 0).symm (i,CircuitDefer.blank 0))).1 = _
  rw [Equiv.apply_symm_apply]

theorem move_branch (i : Fin (2^B.extra x)) {r : ℕ} (ρ : JointOperator (2^q x.n) r) :
    (B.move x).instrument.branch ((B.call x).outcome i) ρ =
      let K := extendReference _ r (B.circuit.K (word x).get (B.room x) i)
      K * ρ * Kᴴ := by
  simp only [move,Instrument.branch,Finset.univ_unique,Finset.sum_singleton,row_outcome]

end
end OwfCommit.PrintedCircuit.Static.Window.Box
