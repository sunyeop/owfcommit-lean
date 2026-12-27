import OwfCommit.Circuits.Ancillas.Verifier
import OwfCommit.Simulation.VerifierInput.Load

/-!
# An unguarded gate list with a measurement of its work suffix

This subclass of adaptive programs suffices to implement the old
clocked gate loader on any prescribed polynomial request domain. A
rejected load is the empty circuit returning an empty report.
-/
namespace OwfCommit.FreshAncilla

open VerifierInputWalk (Steps)
open CircuitDefer (Program Valid)
open CircuitModel (machine)
open SharedOpening (decodeReport)
open SharedOpeningProgram (Hardware)
open GateStreamPaddingOpening (Loaded load)
open GateStream (rawStep)
open ProverInstruments (Action)

noncomputable section
set_option backward.isDefEq.respectTransparency false

structure Simple (q : ℕ) where
  work : ℕ
  gates : Steps (q+work)
  answer : Bits work → Message

namespace Simple

variable {q : ℕ} (A : Simple q)

def body : Program (q+A.work) 0 := [.gates none A.gates]

theorem valid : Valid A.body := by
  simp [Valid,body,CircuitDefer.Op.destination]

def run : Action Message (2^q) :=
  action A.body A.valid (decodeReport ∘ A.answer)

def stopped (q : ℕ) : Simple q := ⟨0,[],fun _ => []⟩

def fromBlock (q : ℕ) (B : GateStream.Block) (fit : q ≤ B.qubits)
    (read : Message → Message) : Simple q where
  work := B.qubits-q
  gates := (Nat.add_sub_of_le fit).symm ▸ B.forward
  answer u := read (List.ofFn u)

theorem fit {q : ℕ} (L : Loaded (2^q)) : q ≤ L.block.qubits := by
  simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using L.fit

def snapshot (M : Hardware) (n q : ℕ) (z : Message) : Simple q :=
  match load M n (2^q) z with
  | none => stopped q
  | some L => fromBlock q L.block (fit L) (fun h => (machine M).read n (z ++ h))

end Simple
end
end OwfCommit.FreshAncilla
