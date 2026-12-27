import OwfCommit.Circuits.Transcript.Decoded
import OwfCommit.Circuits.Transcript.Allocation

/-!
# A simulator producing the private register and a separate event list

Only the verifier and the protocol select the recorder and graph
simulator. For a specific relation, the given public reduction supplies
the graph. After the run the measured bank is decoded by a single NAND
family common to all verifiers, reductions and witnesses.
-/
namespace OwfCommit.TranscriptCircuit

open ArgumentReduction ClassicalInteraction RelationExecution OutputChannel
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm)
open CircuitSimulatorDriver (Decoder)
open CircuitSimulatorSource (tagCharge full_time tagged write column)
open CircuitSimulatorTrace (wires)
open TranscriptBridge (Event)
open TranscriptBuffer (Processor)
open CompiledViews (withReference)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 3200

structure Simulator (H : Processor) where
  record : Subject → Recorder
  circuit : Device → Algorithm
  allocate : ∀ A, Allocation (record A).coefficient (record A).degree
  reader : SlotsDecoder H
  tag : Decoder
  tag_correct : tag.run = SourceSimulator.tagBits

namespace Simulator
variable {K R} (D : WitnessPreservingReduction K R)
  {H : Processor} (S : Simulator H) (A : Subject)

def algorithm := S.circuit (S.record A).verifier

theorem generated :
    FrontierCircuit.Simulation.Generated (S.algorithm A) :=
  FrontierCircuit.Simulation.generated _

theorem statement (S : Simulator H) (x : Message) {d : ℕ} (pos : 0 < d) :
    write x pos =
      fun (i : Fin (2^wires (tagged x d))) (j : Fin (2^wires d)) =>
        column (S.tag.run x) i.val j.val := by
  rw [S.tag_correct]
  exact CircuitSimulatorSource.physical_write x pos

def time (n : ℕ) (x : Message) (d : ℕ) :=
  Allocation.postClock D (S.allocate A) S.reader.charge (S.algorithm A) n x d + tagCharge S.tag x

theorem polynomial : SourceSimulator.Polynomial (id : Subject → Subject) (time D S) :=
  full_time S.tag (Allocation.programs D (processor := fun _ : Subject => H) id S.algorithm
    (fun A => (S.record A).coefficient) (fun A => (S.record A).degree)
    S.allocate (fun _ => S.reader))

/-- The private circuit has no input for a witness, a reference
dimension, an auxiliary-state description or a transcript. -/
def channel (n : ℕ) (x : Message) (d : ℕ) (hd : 2^Nat.clog 2 d = d) :=
  Recorder.simulate D (S.record A) (S.algorithm A) n x d hd

def read (n : ℕ) (x : Message) (d : ℕ) :
    Fin (Recorder.labels D (S.record A) n x d) → List Event :=
  S.reader.read n (Recorder.room D (S.record A) n x d)

theorem read_output (n : ℕ) (x : Message) (d : ℕ)
    (v : Fin (Recorder.labels D (S.record A) n x d)) :
    let b := Recorder.room D (S.record A) n x d
    CircuitNP.decode ((S.reader.layout (slotsWidth n b)).run (slotsInput n b v)) =
      TranscriptBuffer.encode (read D S A n x d v) := by
  intro b
  rw [read,SlotsDecoder.read_eq]
  exact S.reader.output _ _ _

/-- The common bound includes the time to produce the statement tag,
the allocator and decoder. This inequality counts the actual output
length separately on every possible measured value. -/
theorem count (n : ℕ) (x : Message) (d : ℕ)
    (v : Fin (Recorder.labels D (S.record A) n x d)) :
    let b := Recorder.room D (S.record A) n x d
    let t := slotsWidth n b
    enlargedClock D (S.record A).coefficient (S.record A).degree (S.algorithm A) n x d +
      ((slotsInput n b v).length + S.reader.writer.fuel t + (S.reader.layout t).wireCount +
        ((S.reader.layout t).capacity+1) + (TranscriptBuffer.encode (read D S A n x d v)).length) +
      Allocation.sourceCharge D (S.allocate A) n x d + tagCharge S.tag x ≤ time D S A n x d := by
  intro b t
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (S.reader.count n b v) _) _) _

end Simulator
end
end OwfCommit.TranscriptCircuit
