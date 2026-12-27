import OwfCommit.Circuits.Printing.Timing
import OwfCommit.Circuits.Printing.Reader
import OwfCommit.Circuits.Printing.Security

/-!
# Finite classical control for the single-circuit simulator

The selector reads the same public input as the circuit generator.
Two header readers, a validator, the gate-count reader and indexed
instruction access are independent of the protocol.
-/
namespace OwfCommit.PrintedCircuit

open WordAlgorithmJoin (digits)
open CircuitFrames (unpack)
open PrivateDimension (selection compute_field)
open CanonicalCircuit (readCircuit readCircuit_time)
open CanonicalCircuit.Validation (count)
open WordAlgorithmGrowth (Poly)
open UniformTuringMachine (Polynomial computes_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

theorem route : ∃ U : Writer, ∀ b : Request, U.output b.input = selection b.d := by
  have F : Request.Generates (fun b => selection b.d) :=
    compute_field (d := Request.d) (tail := Request.x) Request.room
      (WordAlgorithmPair.tail Request.room)
  obtain ⟨u,t,e⟩ := CircuitSimulatorMask.total F
  exact ⟨⟨u,(computes_iff u).mpr t⟩,e⟩

def headOf := digits fun w : Message => (unpack w).1
def restOf (w : Message) := (unpack w).2
def validate (w : Message) := [(readCircuit w).isSome]
def gates := digits count

structure Control (W : Writer) where
  selector : Writer
  correct : ∀ b : Request, selector.output b.input = selection b.d
  time : ℕ → ℕ
  bound : Poly id time
  generate : Timed time W.output
  select : Timed time selector.output
  header : Timed time headOf
  rest : Timed time restOf
  check : Timed time validate
  length : Timed time gates
  step : Timed time Reader.fetch

theorem control (W : Writer) : Nonempty (Control W) := by
  obtain ⟨U,e⟩ := route
  let fs := [W.output,U.output,headOf,restOf,validate,gates,Reader.fetch]
  have tables : ∀ f ∈ fs, Polynomial List.length id f := by
    simp only [fs,List.forall_mem_cons]
    exact ⟨W.time,U.time,Reader.split.1,Reader.split.2,readCircuit_time,
      Reader.access.2.1,Reader.access.2.2,fun _ h => by cases h⟩
  obtain ⟨t,b,h⟩ := common_time fs tables
  simp only [fs,List.forall_mem_cons] at h
  obtain ⟨a,s,d,r,v,k,g,_⟩ := h
  exact ⟨U,e,t,b,a,s,d,r,v,k,g⟩

namespace Writer
variable (W : Writer)

def capacity (b : Request) := (unpack (W.output b.input)).1
def body (b : Request) := (unpack (W.output b.input)).2
def span (b : Request) :=
  b.bytes + (W.output b.input).length + (W.body b).length + (W.body b).length + 1

theorem capacity_bound : Poly Request.size W.capacity := by
  have p := (Reader.split.1.length (WordAlgorithmGrowth.self _)).compose
    (a := fun b : Request => W.output b.input) W.source_size
  simp only [WordAlgorithmJoin.digits_length] at p
  exact p

theorem body_bound : Poly Request.size (fun b => (W.body b).length) :=
  (Reader.split.2.length (WordAlgorithmGrowth.self _)).compose
    (a := fun b : Request => W.output b.input) W.source_size

theorem span_bound : Poly Request.size W.span :=
  ((((Poly.add Request.budget W.source_size).add W.body_bound).add W.body_bound).add
    (WordAlgorithmGrowth.const _ 1))

end Writer
end
end OwfCommit.PrintedCircuit
