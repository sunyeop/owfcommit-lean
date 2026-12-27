import OwfCommit.Transcripts.Simulation.Basic
import OwfCommit.Transcripts.Encoding.Network
import OwfCommit.Transcripts.Encoding.Prediction

/-!
# The NP argument with a polynomial classical transcript buffer

One uniform NAND processor records and reads the public messages. For each
verifier, a generator computes the required capacity and circuit from the
public input size. The real transcript fits throughout all repetitions.

The cost estimate covers classical logging and readout. Statistical
simulation of the whole external record uses a separate finite-dimensional
construction whose running time is outside this estimate.
-/
namespace OwfCommit.TranscriptBuffer
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open OutputChannel CompiledViews CompactReceiver TranscriptBridge
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 3200
set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false

open CircuitModel (Network)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)
open TargetReductionEndpoint (publicIndex code costs)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open ArgumentImplementationAvailable SharedOpeningProgram
open HonestImplementationTiming (Efficient)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "S₀" => MeasuredBranchSimulator.rounds P₀ G₀

local notation "F₀" => TrafficCalendar.codec (I₀).wire g₀
local notation "L₀" => TrafficArgument.incoming I₀ g₀

theorem public_capacity_of_presentations {K R} (D : WitnessPreservingReduction K R)
    {A : NativePrograms} (family : ∀ V : A.Verifier, Presentation A V) :
    Capacity D A (protocol hf) := by
  obtain ⟨U,p,hg⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  have E := HonestImplementationEndpoint.machine
    (normalized hf).secure (code hf) (normalized hf).code
  exact capacity_of_presentations E D family p hg

/-- For each verifier, a polynomial in the public input size bounds the
encoded transcript of every real execution. -/
theorem public_capacity {K R} (D : WitnessPreservingReduction K R) :
    Capacity D ((N₀).toWire F₀ L₀) (protocol hf) := by
  rw [InputSizedVerifier.compact_toWire]
  exact public_capacity_of_presentations hf D nativePresentation

theorem public_network_capacity {K R} (D : WitnessPreservingReduction K R) :
    Capacity D Network.programs (protocol hf) :=
  public_capacity_of_presentations hf D networkPresentation

theorem public_controller_capacity {K R} (D : WitnessPreservingReduction K R) :
    Capacity D CircuitModel.verifiers (protocol hf) :=
  public_capacity_of_presentations hf D controllerPresentation

/-- This is about wire events of the network itself, even for a network
whose retained memory omits the messages. The simulator used for the
external log is the canonical finite-dimensional one. -/
theorem public_network_buffers {K R} (D : WitnessPreservingReduction K R)
    (H : Processor) (S : RoundFamily native) (select : Network → Hardware) :
    Buffers D (protocol hf) H F₀ L₀ (CompactVerifier.Programs.ofWire F₀ L₀ Network.programs)
      (fun A => S (select A)) :=
  network_buffers D F₀ L₀ S select H (T := FixedExecution.sender)
    (FixedExecution.commitment hf).2.2.1 (public_network_capacity hf D)

/-- Keep the compiler and retained simulator of the NP argument. Require a
lossless classical recording schedule for each public verifier and for
each network, using the same processor. -/
def WithProcessor (H : Processor) (R : Relation) : Prop :=
  ∃ D : Compiler R,
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction
      SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀ S₀
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time ∧
    RetainedView.Readouts (R := R) (TrafficArgument.views I₀ g₀ D.toBinary.toReduction N₀ S₀)
      (protocol hf) id ∧
    Logs D.toBinary.toReduction (TrafficCalendar.codec (I₀).wire g₀)
      (TrafficArgument.incoming I₀ g₀) N₀ S₀ (protocol hf) ∧
    CircuitLogs D.toBinary.toReduction (TrafficCalendar.codec (I₀).wire g₀)
      (TrafficArgument.incoming I₀ g₀) N₀ S₀ (protocol hf)
      (CircuitSimulator.compile
        (A := (N₀).toWire (TrafficCalendar.codec (I₀).wire g₀)
          (TrafficArgument.incoming I₀ g₀)) G₀) ∧
    Buffers D.toBinary.toReduction (protocol hf) H F₀ L₀ N₀ S₀ ∧
    ∀ A : Network, Scheduled D.toBinary.toReduction Network.programs A (protocol hf) H

/-- Equip the argument with the given processor. The recording schedule
uses the public traffic bound for the chosen source reduction. -/
theorem extend (H : Processor) {R : Relation} (h : TranscriptBridge.Argument hf R) :
    WithProcessor hf H R := by
  obtain ⟨D,old,readouts,logs,circuits⟩ := h
  exact ⟨D,old,readouts,logs,circuits,
    buffers D.toBinary.toReduction (protocol hf) H F₀ L₀ N₀ S₀
      (U := FixedExecution.sender) (FixedExecution.commitment hf).2.2.1
      (public_capacity hf D.toBinary.toReduction),
    fun A => schedule _ Network.programs A (protocol hf) H
      (public_network_capacity hf D.toBinary.toReduction)⟩

def Argument (R : Relation) := ∃ H : Processor, WithProcessor hf H R

theorem argument (R : Relation) (hR : MachineNP.IsNP R) : Argument hf R := by
  obtain ⟨H⟩ := processor
  exact ⟨H,extend hf H (TranscriptBridge.argument hf R hR)⟩

/-- The online processor is fixed before the one-way function, relation,
security parameter and verifier are chosen. -/
theorem one_processor : ∃ H : Processor,
    ∀ {d' : ℕ → ℕ} {f' : FunctionFamily d'} (h : Secure f') (R : Relation),
      MachineNP.IsNP R → WithProcessor h H R := by
  obtain ⟨H⟩ := processor
  exact ⟨H,fun h R hR => extend h H (TranscriptBridge.argument h R hR)⟩

end
end OwfCommit.TranscriptBuffer
