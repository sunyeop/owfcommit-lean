import OwfCommit.Circuits.UniformSecurity
import OwfCommit.Circuits.Ancillas.Security
import OwfCommit.Circuits.Transcript.Basic
import OwfCommit.Circuits.Transcript.MaskSize
import OwfCommit.Circuits.Ancillas.Swap

/-!
# A common NP reduction for verifier views with a separate transcript

The reduction is fixed across statements and verifier experiments. To
preserve a record independently of the verifier's own memory, the simulator
runs the graph simulation on an enlarged private register.
-/
namespace OwfCommit.TranscriptSecurity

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
set_option maxHeartbeats 1500000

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
A reduction for `R` with device and adaptive verifier security, retained
readouts, and simulation of the separately recorded public events by `T`.
-/
def Argument {U : Processor} (T : TranscriptCircuit.Simulator U) (R : Relation) : Prop :=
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
      UniformCircuitSecurity.Adaptive D (protocol h.secure) U F₀ L₀ S₀ q ∧
      (∀ W, TranscriptBridge.Terminal.Public h.secure D.toBinary.toReduction W U) ∧
      CircuitReadout.DeviceFields D.toBinary.toReduction F₀ L₀ (protocol h.secure) S₀ q ∧
      CircuitReadout.OriginalFields D.toBinary.toReduction F₀ L₀ (protocol h.secure) S₀ q ∧
      FreshAncilla.Argument (protocol h.secure) D U F₀ L₀ S₀ q ∧
      TranscriptCircuit.Simulator.Secure D.toBinary.toReduction T (protocol h.secure)

variable {U : Processor} (T : TranscriptCircuit.Simulator U)

/--
Add the recorder guarantees of `T` to the argument using the same
reduction, transcript processor and verifier hardware selection.
-/
theorem extend (complete : TranscriptCircuit.Complete (protocol h.secure) T)
    {R : Relation} (old : UniformCircuitSecurity.Argument h U R) :
    Argument h T R := by
  obtain ⟨D,H,reads,hon,bounds,v,p,q,sec,logs,buffers,paths,ad,w⟩ := old
  exact ⟨D,H,reads,hon,bounds,v,p,q,sec,logs,buffers,paths,ad,w,
    CircuitReadout.device _ F₀ L₀ _ S₀ q logs,
    CircuitReadout.original _ F₀ L₀ _ S₀ q ad.logs,
    FreshAncilla.argument D U F₀ L₀ S₀ q h.secure sec,
    complete.secure D.toBinary.toReduction⟩

theorem original {R : Relation} (a : Argument h T R) : UniformCircuitSecurity.Argument h U R := by
  obtain ⟨D,H,reads,hon,bounds,v,p,q,sec,logs,buffers,paths,ad,w,_⟩ := a
  exact ⟨D,H,reads,hon,bounds,v,p,q,sec,logs,buffers,paths,ad,w⟩

/--
Given a complete recorder simulator for this protocol, the recorded
argument is equivalent to the retained-state machine argument for `R`.
-/
theorem argument_iff (complete : TranscriptCircuit.Complete (protocol h.secure) T)
    (R : Relation) :
    Argument h T R ↔ RetainedView.Argument h.secure R :=
  (show Argument h T R ↔ UniformCircuitSecurity.Argument h U R from
    ⟨original h T,extend h T complete⟩).trans (UniformCircuitSecurity.argument_iff h U R)

theorem from_np (complete : TranscriptCircuit.Complete (protocol h.secure) T)
    (R : Relation) (np : IsNP R) : Argument h T R :=
  extend h T complete (UniformCircuitSecurity.from_np h U R np)

end
end OwfCommit.TranscriptSecurity
