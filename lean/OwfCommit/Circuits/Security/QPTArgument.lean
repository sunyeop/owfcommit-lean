import OwfCommit.Circuits.Uniform.Canonical
import OwfCommit.Circuits.Frontier.Cost
import OwfCommit.Circuits.Frontier.Honest
import OwfCommit.Circuits.Security.QPTAdaptive
import OwfCommit.Transcripts.Simulation.Terminal

/-!
# A common NP reduction for machine and circuit verifiers

For a fixed verifier the selected simulator hardware is independent of the
witness, reference system, initial state and readout. The verifier's own
program implements the logging operation.
-/
namespace OwfCommit.UniformCircuitSecurity

open ArgumentReduction
open TargetReductionEndpoint (publicIndex code costs)
open LengthNormalization (normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open HonestImplementationTiming (Efficient)
open MachineNP (IsNP)
open TranscriptBuffer (Processor)
open FrontierCircuit (Device)
open CanonicalCircuit (OWF)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1100000

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

local notation "I₀" => publicIndex h.secure
local notation "g₀" => (normalized h.secure).g
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized h.secure).secure (code h.secure) (normalized h.secure).code)
local notation "F₀" => TrafficCalendar.codec (I₀).wire g₀
local notation "L₀" => TrafficArgument.incoming I₀ g₀
local notation "S₀" => MeasuredBranchSimulator.rounds
  (A := (N₀).toWire F₀ L₀) P₀ G₀

/--
For a relation `R` and transcript processor `U`, one reduction supports
the argument experiments, the honest circuits, the verifier simulations
and the corresponding resource bounds.
-/
def Argument (U : Processor) (R : Relation) : Prop :=
  ∃ D : Compiler R,
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction
      SenderMachine.interpreter (CircuitModel.installed R) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs h.secure)) N₀ S₀
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time ∧
    RetainedView.Readouts (R := R) (TrafficArgument.views I₀ g₀ D.toBinary.toReduction N₀ S₀)
      (protocol h.secure) id ∧
    FrontierCircuit.Honest.Argument (protocol h.secure) D ∧
    CircuitResources.Argument D (protocol h.secure) ∧
    (∀ A, Device.VerifierCost D (protocol h.secure) A) ∧
    (∀ B : Device.FalseProver R, Device.ProverCost D.toBinary.toReduction (protocol h.secure) B) ∧
    ∃ q, Device.Security D.toBinary.toReduction S₀ (protocol h.secure) q ∧
      Device.Logged D.toBinary.toReduction F₀ L₀ S₀ (protocol h.secure) q ∧
      TranscriptBuffer.Buffers D.toBinary.toReduction (protocol h.secure) U F₀ L₀
        (Device.compact F₀ L₀) (fun A => S₀ (q A)) ∧
      (∀ A : Device, TranscriptBuffer.Scheduled D.toBinary.toReduction
        Device.programs A (protocol h.secure) U) ∧
      Adaptive D (protocol h.secure) U F₀ L₀ S₀ q ∧
      ∀ W, TranscriptBridge.Terminal.Public h.secure D.toBinary.toReduction W U

theorem argument (U : Processor) {R : Relation}
    (old : RetainedView.Argument h.secure R) : Argument h U R := by
  obtain ⟨D,H,reads,hon,bounds,_,⟨s,net,_⟩,_⟩ :=
    GateProgramSecurity.with_processor h.secure U old
  have tr := Device.transfer D.toBinary.toReduction S₀ net
  exact ⟨D,H,reads,FrontierCircuit.Honest.argument hon,bounds,
    fun A => Device.verifier_cost h.secure A D, Device.prover_cost h.secure _,
    Device.select s,tr,
    Device.logged _ F₀ L₀ S₀ (protocol h.secure) (Device.select s)
      (U := FixedExecution.sender) (FixedExecution.commitment h.secure).2.2.1 tr,
    Device.buffers _ F₀ L₀ S₀ (Device.select s) h.secure U,
    Device.scheduled _ h.secure U,adaptive D U F₀ L₀ S₀ _ h.secure tr,
    fun W => TranscriptBridge.Terminal.public_schedule h.secure _ W U⟩

/--
With the one-wayness assumption fixed, the circuit argument and the
retained-state machine argument imply each other for the same relation.
-/
theorem argument_iff (U : Processor) (R : Relation) :
    Argument h U R ↔ RetainedView.Argument h.secure R := by
  refine ⟨?_,argument h U⟩
  rintro ⟨D,H,reads,_⟩
  exact ⟨D,H,reads⟩

theorem from_np (U : Processor) (R : Relation) (r : IsNP R) : Argument h U R :=
  argument h U (GateProgramSecurity.argument_original h.secure
    ((FrontierCircuit.security_from_frontier_circuits ((CanonicalCircuit.owf_iff f).mp h)).arguments R r))

/--
Choose one transcript processor before the one-way family or NP relation.
-/
theorem one_processor :
    ∃ U : Processor, ∀ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g) R,
      IsNP R → Argument a U R := by
  obtain ⟨U⟩ := TranscriptBuffer.processor
  exact ⟨U,fun _ _ a => from_np a U⟩

end
end OwfCommit.UniformCircuitSecurity
