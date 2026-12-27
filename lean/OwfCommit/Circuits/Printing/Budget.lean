import OwfCommit.Circuits.Printing.Control

/-!
# A worst-case bound for printing, reading and executing a circuit

There are seven fixed machine calls, then one indexed lookup for each
gate. Each call is timed including its input and output transfers.
The charge also covers the wires, the gates, the final measurement and
the classical transcript decoder on every possible measurement value.
-/
namespace OwfCommit.PrintedCircuit

open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmPair (pack pack_len)
open TranscriptCircuit (SlotsDecoder slotsWidth slotsInput)
open TranscriptBuffer (Processor encode)
open CanonicalCircuit (readCircuit)
open CanonicalCircuit.Validation (width count)
open FrontierCircuit (alphabet read)
open VerifierInputField (peek)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

namespace Control
variable {W : Writer} (C : Control W) {H : Processor} (L : SlotsDecoder H)

def charge (b : Request) :=
  ((W.body b).length + 7) * C.time (W.span b) + 3*(W.body b).length +
    L.charge b.n (W.capacity b)

theorem polynomial : Poly Request.size (C.charge L) := by
  have n : Poly Request.size Request.n := (self _).mono (by intro b; unfold Request.size; omega)
  have p := C.bound.compose (a := W.span) W.span_bound
  exact (((W.body_bound.add (const _ 7)).mul p).add ((const _ 3).mul W.body_bound)).add
    (L.charge_poly n W.capacity_bound)

abbrev Label (W : Writer) (b : Request) :=
  Fin (2^((b.n+1)^2*(W.capacity b+2)))

def readCost (b : Request) (j : Label W b) :=
  let B := W.capacity b
  let t := slotsWidth b.n B
  (slotsInput b.n B j).length + L.writer.fuel t + (L.layout t).wireCount +
    ((L.layout t).capacity+1) + (encode (L.read b.n B j)).length

theorem count_le (b : Request) (q g : ℕ) (size : q+g+2 ≤ (W.body b).length)
    (j : Label W b) :
    (g+7) * C.time (W.span b) + (3*q+g) + readCost L b j ≤ C.charge L b := by
  apply Nat.add_le_add _ (L.count _ _ j)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

structure Bounds (b : Request) (q : ℕ) (G : Circuit q) : Prop where
  parsed : readCircuit (W.body b) = some ⟨q,G⟩
  allowed : Circuit.IsOver alphabet G
  accepted : validate (W.body b) = [true]
  shape : CanonicalCircuit.Validation.width (W.body b) = q ∧
    CanonicalCircuit.Validation.count (W.body b) = G.length
  inputs : b.bytes ≤ W.span b ∧ (W.output b.input).length ≤ W.span b ∧
    (W.body b).length ≤ W.span b
  indexed : ∀ i (hi : i < G.length),
    (pack i (W.body b)).length ≤ W.span b ∧
      FrontierCircuit.read q (peek (Reader.fetch (pack i (W.body b)))) = some G[i]
  measured : ∀ j : Label W b,
    let B := W.capacity b
    CircuitNP.decode ((L.layout (slotsWidth b.n B)).run (slotsInput b.n B j)) =
      encode (L.read b.n B j) ∧
    (G.length+7)*C.time (W.span b) + (3*q+G.length) + readCost L b j ≤ C.charge L b

theorem bounds (b : Request) (v : Valid (W.body b)) :
    ∃ (q : ℕ) (G : Circuit q), Bounds C L b q G := by
  obtain ⟨q,G,h,a,size⟩ := v
  obtain ⟨w,k,get⟩ := Reader.native h
  refine ⟨q,G,h,a,?_,⟨w,k⟩,?_,?_,?_⟩
  · rw [validate,h]
    rfl
  · unfold Writer.span
    omega
  · intro i hi
    exact ⟨by rw [pack_len,Writer.span]; omega,get i hi⟩
  · intro j B
    rw [L.read_eq]
    exact ⟨L.output _ _ _,count_le C L b q G.length size j⟩

end Control
end
end OwfCommit.PrintedCircuit
