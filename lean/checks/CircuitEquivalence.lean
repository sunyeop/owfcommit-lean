import OwfCommit.Circuits.Frontier.Basic
import OwfCommit.Circuits.Uniform.StandardOnline
import OwfCommit.Strings.External.BridgeEnvelopeScalar

/-!
Cross-model regressions. The examples consume the actual theorem results.
They also check the empty register and rejecting control-address cases.
-/
namespace OwfCommit.CircuitEquivalenceChecks

open CircuitModel (Network)
open CircuitTMReverse (ArrayNetwork)
open ProtocolConstructionEndpoint (protocol)
open FairTapeMachine (Code original)
open UniformInverter (backend)
open WordAlgorithmGrowth (Poly)
open SharedOpeningProgram (Hardware)
open Cslib.Quantum (Circuit GateCode)
open VerifierInputWalk (Steps)
open FrontierCircuit (lower alphabet interpret)
open FiniteGateSet (basis)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000

-- A Hadamard takes no controls, the other gates use disjoint positions.
#guard (lower 0 ⟨true,0,[]⟩).isNone
#guard (lower 1 ⟨true,0,[]⟩).isSome
#guard (lower 2 ⟨true,0,[1]⟩).isNone
#guard (lower 3 ⟨false,0,[1,2]⟩).isSome
#guard (lower 3 ⟨false,0,[1,1]⟩).isNone
#guard (lower 3 ⟨false,0,[1,0]⟩).isNone
#guard (lower 3 ⟨false,0,[1,3]⟩).isNone
#guard (lower 4 ⟨false,0,[1,2,3]⟩).isNone

example (q : ℕ) (C : Circuit q) (h : Circuit.IsOver alphabet C) :
    ∃ w : Steps q, interpret w = C ∧ w.length = C.length ∧
      ∀ x y, Circuit.measure C x y =
        ENNReal.ofReal (‖SimulatorCost.run w (basis q y) (basis q x)‖ ^ 2) := by
  obtain ⟨w,rfl⟩ := (FrontierCircuit.alphabet_iff C).mp h
  exact ⟨w,rfl,(FrontierCircuit.interpret_length w).symm,
    FrontierCircuit.interpret_measure w⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d}

-- The circuit hypothesis supplies both the evaluator and the output width.
example (h : FrontierCircuit.OWF f) :
    CircuitStandard.Width d ∧ GateProgramSecurity.Result h.secure :=
  ⟨((FrontierCircuit.evaluated_iff f).mp h.1).width,FrontierCircuit.security_from_frontier_circuits h⟩

example (E : FrontierCircuit.Evaluated f) :
    FrontierCircuit.Hard f ↔ IsPostQuantumOWF (original backend d) f :=
  FrontierCircuit.exact_iff E

-- Existence permits normalization. The fixed-function case above has an evaluator.
example : (∃ w g, FrontierCircuit.OWF (d := w) g) ↔
    ∃ w g, IsPostQuantumOWF (original backend w) g :=
  FrontierCircuit.existence_iff.symm

-- Both directions include all failures and all sizes, with a common generated width.
example (h : CircuitStandard.Width d) (p : InverterLaw d) :
    (∃ A : CircuitAdaptiveInverter.Inverter, A.run d = p) ↔
      ∃ C : Code backend d, C.run = p :=
  (CircuitStandard.adaptive_law_iff h p).symm.trans
    (CircuitStandard.law_iff h p)

example (P : BitProtocol) (r : Poly id P.rounds) :
    CollapseBinding ArrayNetwork.execution P ↔
      CollapseBinding FixedExecution.execution P :=
  ArrayNetwork.binding_machine_iff P r

example (P : BitProtocol) (r : Poly id P.rounds) (g : ℕ → ℝ) :
    (∃ B : Network, Network.gap Network.execution P B = g) ↔
      ∃ M : Hardware, Network.gap FixedExecution.execution P M = g :=
  Network.gaps P r g

-- The same compiled verifier works at every size and for every reference.
example (h : FrontierCircuit.OWF f) :
    ∃ s : Network → Hardware, ∀ A, Network.Equivalent (protocol h.secure) A (s A) :=
  Network.compile h.secure

example (h : FrontierCircuit.OWF f) (R : ArgumentReduction.Relation) (hR : MachineNP.IsNP R) :
    RetainedView.Argument h.secure R ∧ GateProgramSecurity.Argument h.secure R := by
  have a := (FrontierCircuit.security_from_frontier_circuits h).arguments R hR
  exact ⟨GateProgramSecurity.argument_original _ a,a⟩

-- Correctness of the log processor is a separate result from efficient
-- simulation of a recoverable field.
#check TranscriptBuffer.one_processor
#check TranscriptBridge.predicted_distance
#check TranscriptBridge.erased_bit
#check LengthBridge.binding_iff_mean_square
#check CircuitPublicLength.separation
#check UniformTuringMachine.external_iff_direct
#check CircuitStandardControl.compile
#check CircuitStandardControl.Block.Implements.joint
#check CircuitStandardControl.Block.roundtrip
#check CircuitModel.NandProver.strategy_iff
#check ArrayNetwork.false_strategy_iff
#check ArrayNetwork.Security.joint
#check CircuitVerifierCost.worst_case
#check GateProgramSecurity.total
#check FrontierCircuit.security_from_frontier_circuits

end OwfCommit.CircuitEquivalenceChecks
