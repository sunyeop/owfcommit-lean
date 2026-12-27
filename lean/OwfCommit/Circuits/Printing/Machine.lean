import OwfCommit.Circuits.Printing.Capture

/-!
# A length-uniform simulator with a classical capacity field

The header printer computes the record capacity from the public request. The
gate list and register widths depend only on the length of its encoding. The
machine receives the private state without a description of it and leaves the
reference system untouched.
-/
namespace OwfCommit.PrintedCircuit.Static

open TranscriptCircuit (SlotsDecoder)
open PrivateDimension (Selector)
open UniformTuringMachine (computes_iff)
open TranscriptBuffer (Processor)
open WordAlgorithmGrowth (Poly self const)
open CircuitFrames (unpack)
open ClassicalInteraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

/--
A classical header writer and a uniform circuit family. The log decoder is
a separate parameter so several machines may share it.
-/
structure Machine where
  header : Writer
  family : Family
  uniform : family.Uniform

namespace Machine
variable {H : Processor} (M : Machine) (L : SlotsDecoder H)

/-- The length of the header output encodes the number of record slots. -/
def slots (b : Request) := (M.header.output b.input).length

def simulate (b : Request) {r} (ρ : JointOperator b.d r) :=
  capture M.family L b (M.slots b) ρ

/--
Combine the header computation, dimension selection, circuit cost and
decoding of the requested number of record slots.
-/
def charge (L : SlotsDecoder H) (C : Selector) (t : ℕ → ℕ) (b : Request) :=
  t b.bytes + C.charge b.d + 3*M.family.size b.bytes + L.charge b.n (M.slots b)

theorem clock (C : Selector) :
    ∃ t, Timed t M.header.output ∧ Poly Request.size (M.charge L C t) := by
  obtain ⟨t,h,e⟩ := timed M.header.time
  have N : Poly Request.size Request.n := (self _).mono (by intro b; unfold Request.size; omega)
  have P : Poly Request.size (fun b => Nat.clog 2 b.d) :=
    (self _).mono fun _ => Nat.le_add_left _ _
  have u := h.compose (a := Request.bytes) Request.budget
  have v := C.cost.compose (a := Request.d) P
  have w := M.uniform.bounded.compose (a := Request.bytes) Request.budget
  exact ⟨t,e,((u.add v).add ((const _ 3).mul w)).add (L.charge_poly N M.header.source_size)⟩

end Machine

def capacityWriter (W : Writer) : Writer where
  output v := headOf (W.output v)
  time := (computes_iff _).mpr (((computes_iff _).mp W.time).seq
    ((((computes_iff _).mp Reader.split.1).restrict W.output).raise W.bound))

theorem capacity_length (W : Writer) (b : Request) :
    ((capacityWriter W).output b.input).length = W.capacity b := by
  change (WordAlgorithmJoin.digits (fun w : Message => (unpack w).1) (W.output b.input)).length = _
  rw [WordAlgorithmJoin.digits_length]
  rfl

theorem build (W : Writer) :
    ∃ M : Machine, Implements (bodyWriter W) M.family ∧ ∀ b, M.slots b = W.capacity b := by
  obtain ⟨F,h⟩ := compile (bodyWriter W)
  exact ⟨⟨capacityWriter W,F,h.uniform⟩,h,capacity_length W⟩

end
end OwfCommit.PrintedCircuit.Static
