import OwfCommit.Circuits.Printing.Panel

/-!
# A single bound for generation, circuit execution and classical decoding

Charge the unary generator on each call, even if a precomputed circuit
could have been reused. The bound includes all eight initial TM0 calls,
each indexed instruction read, header construction on the actual input,
the dimension selector, and the decoder on every measured log value.
-/
namespace OwfCommit.PrintedCircuit.Static.Machine

open PrivateDimension (Selector)
open TranscriptCircuit (SlotsDecoder slotsInput slotsWidth)
open TranscriptBuffer (Processor encode)
open WordAlgorithmGrowth (Poly self)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000

variable {H : Processor} (M : Machine) (L : SlotsDecoder H)
  (U : Selector) (G : Panel M.family) (t : ℕ → ℕ)

def bill (b : Request) :=
  b.bytes + t b.bytes + U.charge b.d + G.charge b.bytes + L.charge b.n (M.slots b)

theorem polynomial (h : Poly id t) : Poly Request.size (M.bill L U G t) := by
  have N : Poly Request.size Request.n := (self _).mono (by intro b; unfold Request.size; omega)
  have P : Poly Request.size (fun b => Nat.clog 2 b.d) :=
    (self _).mono fun _ => Nat.le_add_left _ _
  have a := h.compose (a := Request.bytes) Request.budget
  have u := U.cost.compose (a := Request.d) P
  have g := G.polynomial.compose (a := Request.bytes) Request.budget
  exact (((Poly.add Request.budget a).add u).add g).add (L.charge_poly N M.header.source_size)

abbrev Label (b : Request) :=
  Fin (2^((b.n+1)^2*(M.slots b+2)))

def readCost (b : Request) (j : M.Label b) :=
  let B := M.slots b
  let k := slotsWidth b.n B
  (slotsInput b.n B j).length + L.writer.fuel k + (L.layout k).wireCount +
    ((L.layout k).capacity+1) + (encode (L.read b.n B j)).length

/--
One polynomial upper bound covers every simulator request and every
measured record. It counts the header, dimension selector, gate-list
generation, indexed gate reads, circuit execution and decoding.
-/
structure Timetable : Prop where
  header : Timed t M.header.output
  controlled : ∀ n, G.Bounds n
  bounded : Poly Request.size (M.bill L U G t)
  measured : ∀ b (j : M.Label b),
    let n := b.bytes
    let k := (M.family.device n).length
    let q := M.family.data n + (n+M.family.work n)
    let w := slotsWidth b.n (M.slots b)
    CircuitNP.decode ((L.layout w).run (slotsInput b.n (M.slots b) j)) =
      encode (L.read b.n (M.slots b) j) ∧
    n + t n + U.charge b.d + ((k+8)*G.time (G.span n) + (3*q+k)) +
      M.readCost L b j ≤ M.bill L U G t b

/--
For the given machine, decoder and selector, choose a single controller
and a polynomial running-time bound before any request is known.
-/
theorem timetable : ∃ (G : Panel M.family) (t : ℕ → ℕ), M.Timetable L U G t := by
  obtain ⟨T⟩ := Family.panel M.uniform
  obtain ⟨a,h,e⟩ := timed M.header.time
  refine ⟨T,a,e,T.bounds,M.polynomial L U T a h,?_⟩
  intro b j n k q w
  rw [L.read_eq]
  refine ⟨L.output _ _ _,Nat.add_le_add ?_ (L.count _ _ j)⟩
  exact Nat.add_le_add_left (T.bounds n).cost _

end
end OwfCommit.PrintedCircuit.Static.Machine
