import OwfCommit.Transcripts.Simulation.TerminalReadout
import OwfCommit.Circuits.Frontier.Log

/-!
# Uniform recording and readout for public verifier presentations

One writer and one reader work for all relations, private input sizes and
verifier presentations. For a fixed presentation their generators compute
the capacity from the public input size. These bounds concern the classical
recording and readout operations.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open FrontierCircuit (Device)
open CircuitModel (Network)
open TranscriptBuffer (Processor Presentation networkPresentation)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)
open ProtocolConstructionEndpoint (protocol)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth (Poly)
noncomputable section
set_option maxHeartbeats 820000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
  {K R} (D : WitnessPreservingReduction K R) (W : Writer) (H : Processor)

/-- A single honest implementation and polynomial bound on wire traffic
work for every verifier presentation. Each presentation has its own
schedule for the writer and reader. -/
def Public : Prop :=
  ∃ (E : Protocol (protocol hf)) (U : ℕ → ℕ), Poly id U ∧
    (∀ n, Guard (protocol hf) n (U n)) ∧
    ∀ {A : NativePrograms} {V : A.Verifier} (S : Presentation A V), Scheduled S E D W H U

theorem public_schedule : Public hf D W H := by
  obtain ⟨U,p,guard⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  have E := HonestImplementationEndpoint.machine
    (normalized hf).secure (code hf) (normalized hf).code
  exact ⟨E,U,p,guard,fun S => schedule S E D W H p guard⟩

/-- The same traffic bound and honest implementation cover both network
and device presentations. -/
theorem schedule_for_networks_and_devices :
    ∃ (E : Protocol (protocol hf)) (U : ℕ → ℕ), Poly id U ∧
      (∀ n, Guard (protocol hf) n (U n)) ∧
      (∀ A : Network, Scheduled (networkPresentation A) E D W H U) ∧
      (∀ A : Device, Scheduled (Device.presentation A) E D W H U) := by
  obtain ⟨E,U,p,guard,all⟩ := public_schedule hf D W H
  exact ⟨E,U,p,guard,fun A => all (networkPresentation A),fun A => all (Device.presentation A)⟩

/-- Choose the writer and reader before the one-way function, relation,
reduction or verifier. The reader also serves as the processor in the
statement of the NP argument with a transcript buffer. -/
theorem exists_common_writer_and_reader : ∃ (writer : Writer) (reader : Processor),
    ∀ {d' : ℕ → ℕ} {f' : FunctionFamily d'} (h : Secure f') (T : Relation),
      MachineNP.IsNP T →
        TranscriptBuffer.WithProcessor h reader T ∧
        ∀ {M} (D' : WitnessPreservingReduction M T), Public h D' writer reader := by
  obtain ⟨writer⟩ := Terminal.writer
  obtain ⟨reader,old⟩ := TranscriptBuffer.one_processor
  exact ⟨writer,reader,fun h T np => ⟨old h T np,fun D' => public_schedule h D' writer reader⟩⟩

end
end OwfCommit.TranscriptBridge.Terminal
