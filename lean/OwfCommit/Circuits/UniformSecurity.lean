import OwfCommit.Circuits.Security.QPTArgument
import OwfCommit.Circuits.Security.QPTReplay
import OwfCommit.Circuits.Frontier.Strings
import OwfCommit.Circuits.GateLists.Label
import OwfCommit.Circuits.Adaptive.Sender
import OwfCommit.Circuits.Uniform.CanonicalRepair
import OwfCommit.Circuits.Inverters.Flag
import OwfCommit.Circuits.Simulation.Oracle

/-!
# Commitments and NP arguments from uniform finite-gate one-wayness

One deterministic `TM0` machine evaluates the function. For each inverter, a
polynomial-time `TM0` machine prints a width and a gate sequence on unary
`n`. The gate alphabet consists of H, T, X, CNOT, Toffoli and their adjoints.
The circuit receives the image on its first wires, with the other wires
initialized to zero. The first `n` measured bits form the candidate preimage.

Interactive participants exchange classical messages. A `Device` uses a pair
of uniformly generated NAND networks and a fixed gate interpreter. The
security statements also cover adaptive programs with explicit measurements
and classical control.
-/
namespace OwfCommit.UniformCircuitSecurity

open ProtocolConstructionEndpoint (protocol)
open CanonicalCircuit (OWF)
open FrontierCircuit (Device)
open MachineNP (IsNP)
open UniformTuringMachine (Polynomial)
open StackProgramUnary (ones)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 980000

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

/--
A uniformly generated reversible implementation of the opening test. Its
signed gap agrees with the sender experiment for every choice of `live`.
When every branch is live, the absolute gap is negligible.
-/
def Labels (P : BitProtocol) (A : Device) : Prop :=
  ∃ L : CircuitLabel.Implementation A, Polynomial id ones L.layout ∧ L.Budget P ∧
    (∀ n live, L.gap P n live = (NativeSenderOpening.test (A.denote.sender n) P n live).signedGap P n) ∧
    Negligible (fun n => ENNReal.ofReal |L.gap P n (fun _ => true)|)

/--
Guarantees for one protocol derived from `h`. They include coherent and
controlled evaluation, bit and string commitment security, resource bounds
for honest and adversarial participants, and one transcript processor for
the NP arguments.
-/
structure Result : Prop where
  original : GateProgramSecurity.Result h.secure
  printers : CanonicalCircuit.PrintedHard f
  flagged : FlaggedInverter.Hard f
  laws : ∀ p : InverterLaw d, (∃ A : FlaggedInverter.Flagged d, A.run = p) ↔
    ∃ B : FairTapeMachine.Code UniformInverter.backend d, B.run = p
  evaluator : Evaluation f
  oracle : ∃ (B : FrontierCircuit.Control.Static d)
      (C : FrontierCircuit.Control.Static (CircuitOracle.controlWidth d)),
    CircuitOracle.Realizes f B ∧ CircuitOracle.Realizes (CircuitOracle.controlled f) C
  honest : FrontierCircuit.Honest.Commitment (protocol h.secure)
  correct : PerfectlyCorrect (protocol h.secure)
  statistical : StatisticallyHiding Device.execution (protocol h.secure)
  binding : CollapseBinding Device.execution (protocol h.secure)
  adaptiveBinding : CollapseBinding AdaptiveSender.execution (protocol h.secure)
  adaptiveCost : ∀ A, AdaptiveSender.Physical (protocol h.secure) A
  senders : ∀ A, Device.SenderCost (protocol h.secure) A
  reversible : ∀ A, Labels (protocol h.secure) A
  replay : Replay (protocol h.secure)
  strings : FrontierCircuit.Strings.Results (protocol h.secure)
  terminal : Nonempty TranscriptBridge.Terminal.Writer
  arguments : ∃ U, ∀ R, IsNP R → Argument h U R

/--
Derive perfect correctness, statistical hiding, collapse binding and NP
arguments in the stated circuit model. The same protocol works for
generated devices and adaptive senders.
-/
theorem security_from_uniform_circuits : Result h := by
  have e := (CanonicalCircuit.owf_iff f).mp h
  have old := FrontierCircuit.security_from_frontier_circuits e
  obtain ⟨U⟩ := TranscriptBuffer.processor
  obtain ⟨bindAdaptive,costAdaptive⟩ := AdaptiveSender.secure h.secure
  exact ⟨old,(CanonicalCircuit.printed_iff f h.1.width).mpr h.2,
    (FlaggedInverter.total_iff f h.1.width).mpr h.2,FlaggedInverter.law_iff h.1.width,
    evaluation_iff.mpr h.1,CircuitOracle.access f h.1,
    FrontierCircuit.Honest.commitment old.honest,old.correct,
    old.statistical,(Device.binding_iff _).mpr old.nandBinding,
    bindAdaptive,costAdaptive,
    Device.sender_cost h.secure,CircuitLabel.security h.secure,replay h,
    FrontierCircuit.Strings.results e,TranscriptBridge.Terminal.writer,U,from_np h U⟩

/--
Assume hardness for circuits that measure a success bit followed by an
`n`-bit candidate. A zero success bit denotes failure.
-/
theorem of_flagged (evaluation : CanonicalCircuit.Evaluated f)
    (hard : FlaggedInverter.Hard f) : ∃ h : OWF f, Result h :=
  let h : OWF f := ⟨evaluation,(FlaggedInverter.total_iff f evaluation.width).mp hard⟩
  ⟨h,security_from_uniform_circuits h⟩

/--
Quantify over all polynomial-time `TM0` printers of candidate circuits.
Invalid descriptions fail the trial, so printers need no validity proof.
-/
theorem of_printers (evaluation : CanonicalCircuit.Evaluated f)
    (hard : CanonicalCircuit.PrintedHard f) :
    ∃ h : OWF f, Result h :=
  let h : OWF f := ⟨evaluation,(CanonicalCircuit.printed_iff f evaluation.width).mp hard⟩
  ⟨h,security_from_uniform_circuits h⟩

/--
An existential machine assumption suffices when the output encoding may
change. The equivalence for a fixed family instead uses exact classical
evaluation of that family.
-/
theorem of_existence
    (old : ∃ (w : ℕ → ℕ) (g : FunctionFamily w),
      IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend w) g) :
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g), Result a := by
  obtain ⟨w,g,a⟩ := CanonicalCircuit.existence_iff.mp old
  exact ⟨w,g,a,security_from_uniform_circuits a⟩

end
end OwfCommit.UniformCircuitSecurity
