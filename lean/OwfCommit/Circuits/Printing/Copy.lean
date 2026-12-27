import OwfCommit.Circuits.Printing.Dialogue
import OwfCommit.Circuits.Printing.Origin

/-!
# Compiling the actual statement source into a native circuit

The public request already includes the security parameter. No extra
input is supplied to the circuit or its observer. The embedding records
how to match the outcomes of the source in the full measurement space,
including the padding and the returned public input.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CircuitAdaptiveSource (request)
open FreshAncilla (action bits results)
open CircuitFreshSource (Source)
open FiniteGateSet (basis)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 2800

structure Copy (B : Source) where
  circuit : Family
  uniform : circuit.Uniform
  fits : ∀ n, B.data n ≤ circuit.data (request n).length
  out : ∀ n, Bits (circuit.extra (request n).length (B.data n)) → Message
  reader : Readable circuit id request B.data out
  index : ∀ n, B.Outcome n ↪ Fin (2^circuit.extra (request n).length (B.data n))

namespace Copy

variable {B : Source} (C : Copy B)

def origin : Origin :=
  ⟨B.data,B.data_width,C.circuit,C.uniform,C.fits,C.out,C.reader⟩

def row (n : ℕ) (b : C.origin.Outcome n) :=
  C.circuit.K (request n).get (C.fits n) b

structure Matches : Prop where
  label : ∀ n i, C.origin.statement n (C.index n i) = B.statement n i
  on : ∀ n i, C.row n (C.index n i) = (B.measure n).instrument.kraus i (0 : Fin 1)
  off : ∀ n b, b ∉ Set.range (C.index n) → C.row n b = 0

theorem compile (B : Source) : ∃ C : Copy B, C.Matches := by
  obtain ⟨U,O⟩ := (FreshAncilla.generated_iff source_framed.fits).mp B.generated
  obtain ⟨W,F,h,a,e,_⟩ := source_framed.print U
  let C : Copy B := {
    circuit := F
    uniform := h.uniform
    fits := fun n => F.reduced (grouping _ _ _) (e n)
    out := fun n => B.out n ∘ F.observe (e n)
    reader := source_framed.observer B.retained U O h.uniform e
    index := fun n => F.liftRow (e n) }
  refine ⟨C,?_,?_,?_⟩
  · intro n i
    change B.out n (F.observe (e n) ((basis _).symm (F.liftRow (e n) i))) = _
    rw [F.observe_lift (e n)]
    rfl
  · intro n i
    exact h.lifted (a n) (e n) (B.valid n) i
  · intro n b g
    exact h.zero (a n) (e n) (B.valid n) b g

end Copy
end
end OwfCommit.PrintedCircuit.Static
