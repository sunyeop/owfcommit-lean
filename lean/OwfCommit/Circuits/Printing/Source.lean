import OwfCommit.Circuits.Printing.Loading
import OwfCommit.Circuits.Printing.Request

/-!
# Preparing one statement and simulating every repetition

The reader checks the gate word. Apart from supplying the private input
on its leading wires, execution only needs clean wires, the final trace
of the tag and the work space, and a measurement of the record.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction ClassicalInteraction Matrix
open CircuitSimulator (Algorithm)
open CircuitSimulatorSource (act)
open CircuitSimulatorTrace (wires)
open TranscriptCircuit (unpad Simulator Recorder extent slots_blank_zero)
open TranscriptBridge (keep)
open TranscriptBuffer (Processor)
open CompiledViews (withReference)
open scoped Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3400

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

def ready (B : Algorithm) (n : ℕ) (x : Message) (d a : ℕ) (hd : 2^wires d = d) :
    Flat (wires (roomDim x d a)) :=
  Flat.preface (header x a hd) (flat B (query D n x d (2^a)))

def executeClean (s : Message) (x : Message) (d a r : ℕ) (ρ : JointOperator d r)
    (fit : 2^wires (roomDim x d a) = roomDim x d a) : Option (Operator ((d*2^a)*r)) :=
  let state := act (clean x d a) ρ
  let v := (runAll (wires (roomDim x d a)) s).map (fun I => I.branch () state)
  v.map fun σ =>
    (withReference (keep d (StatementRegister.width x) (2^a)) r).apply
      ((withReference (unpad fit) r).apply (jointToOperator σ))

theorem execute_ready (B : Algorithm) (n : ℕ) (x : Message) (d a : ℕ) (hd : 2^wires d = d)
    (r : ℕ) (ρ : JointOperator d r) (fit : 2^wires (roomDim x d a) = roomDim x d a) :
    executeClean (ready D B n x d a hd).packet.code x d a r ρ fit =
      some ((withReference (TranscriptCircuit.privateSimulator D B n x d
        (0 : Fin (2^a)) fit) r).apply (jointToOperator ρ)) := by
  rw [TranscriptCircuit.execute_channel]
  dsimp only [executeClean]
  rw [eval_packet,Option.map_some,ready,Flat.preface_apply,loaded_joint,flat_eq]
  dsimp only [query,TranscriptCircuit.execute]
  rw [FrontierCircuit.Simulation.graph_eq]
  rfl

variable {H : Processor} (S : Simulator H) (A : TranscriptCircuit.Subject)

def bankWidth (n : ℕ) (x : Message) (d : ℕ) :=
  extent D (S.record A).coefficient (S.record A).degree n x d

def program (n : ℕ) (x : Message) (d : ℕ) (hd : 2^wires d = d) :=
  ready D (S.algorithm A) n x d (bankWidth D S A n x d) hd

theorem clean_result (n : ℕ) (x : Message) (d : ℕ) (hd : 2^wires d = d) (r : ℕ)
    (ρ : JointOperator d r) :
    executeClean (program D S A n x d hd).packet.code x d (bankWidth D S A n x d) r ρ
      (Recorder.fit D (S.record A) n x d hd) =
    some ((withReference (Simulator.channel D S A n x d hd) r).apply (jointToOperator ρ)) := by
  rw [program,execute_ready,Simulator.channel,Recorder.simulate,Recorder.bank,slots_blank_zero]

end
end OwfCommit.PrintedCircuit
