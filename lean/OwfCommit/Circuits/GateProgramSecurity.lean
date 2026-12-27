import OwfCommit.Circuits.Inverters.OWF
import OwfCommit.Circuits.Security.RelationSecurity
import OwfCommit.Circuits.Honest.Honest
import OwfCommit.Circuits.GateLists.GatesStringBudget
import OwfCommit.Circuits.Adaptive.Inverter
import OwfCommit.Circuits.GateLists.NandSender
import OwfCommit.Circuits.Uniform.NetworkLog
import OwfCommit.Circuits.Participants.Selector
import OwfCommit.Transcripts.Simulation.Basic
import OwfCommit.Circuits.Honest.PublicLength
import OwfCommit.Circuits.Security.Resources
import OwfCommit.Circuits.Uniform.Standard
import OwfCommit.Circuits.Uniform.StandardTotal
import OwfCommit.Circuits.Turing.TMReverseSecurity

/-!
# Commitments and arguments from a uniform circuit assumption

The same constructed commitment protocol is used in the machine and circuit
experiments. For each NP relation, the reduction is shared by the honest
implementations, soundness experiments and verifier simulations. The protocol
construction handles normalization of the function family internally.
-/
namespace OwfCommit.GateProgramSecurity

open ArgumentReduction
open TargetReductionEndpoint (publicIndex code costs)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open HonestImplementationTiming (Efficient)
open MachineNP (IsNP)
open CircuitInverter (OWF OneWay Evaluated)
open CircuitStringCommitment (NandGenerated NandBinding)
open UniformInverter (inputWord)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open CircuitTMReverse (ArrayNetwork)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 950000

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "F₀" => TrafficCalendar.codec (I₀).wire g₀
local notation "L₀" => TrafficArgument.incoming I₀ g₀
local notation "S₀" => MeasuredBranchSimulator.rounds
  (A := (N₀).toWire F₀ L₀) P₀ G₀

/-- The reduction, honest circuits, physical simulator, false-input
experiment and all retained-output guarantees share one compiler. -/
def WithProcessor (U : TranscriptBuffer.Processor) (R : Relation) : Prop :=
  ∃ D : Compiler R,
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction
      SenderMachine.interpreter (CircuitModel.installed R) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀ S₀
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time ∧
    RetainedView.Readouts (R := R) (TrafficArgument.views I₀ g₀ D.toBinary.toReduction N₀ S₀)
      (protocol hf) id ∧
    CircuitHonest.Argument (protocol hf) D ∧
    CircuitResources.Argument D (protocol hf) ∧
    CircuitModel.Security D.toBinary.toReduction S₀ (protocol hf) ∧
    (∃ select, CircuitModel.Network.Security D.toBinary.toReduction S₀ (protocol hf) select ∧
      CircuitModel.Network.Logged D.toBinary.toReduction F₀ L₀ S₀ (protocol hf) select ∧
      ArrayNetwork.Security D.toBinary.toReduction S₀ (protocol hf)
        (ArrayNetwork.select select) ∧
      ArrayNetwork.Logged D.toBinary.toReduction F₀ L₀ S₀ (protocol hf)
        (ArrayNetwork.select select) ∧
      TranscriptBuffer.Buffers D.toBinary.toReduction (protocol hf) U F₀ L₀
        (CircuitModel.Network.compact F₀ L₀) (fun A => S₀ (select A))) ∧
    TranscriptBuffer.Buffers D.toBinary.toReduction (protocol hf) U F₀ L₀ N₀ S₀ ∧
    (∀ A : CircuitModel.Network, TranscriptBuffer.Scheduled D.toBinary.toReduction
      CircuitModel.Network.programs A (protocol hf) U) ∧
    TranscriptBridge.Logs D.toBinary.toReduction F₀ L₀ N₀ S₀ (protocol hf) ∧
    TranscriptBridge.CircuitLogs D.toBinary.toReduction F₀ L₀ N₀ S₀ (protocol hf)
      (CircuitSimulator.compile (A := (N₀).toWire F₀ L₀) G₀)

def Argument (R : Relation) : Prop := ∃ U, WithProcessor hf U R

theorem with_processor (U : TranscriptBuffer.Processor)
    {R : Relation} (old : RetainedView.Argument hf R) : WithProcessor hf U R := by
  obtain ⟨select,e⟩ := CircuitModel.Network.compile hf
  obtain ⟨D,H,read,log,clog,buffers,schedule⟩ :=
    TranscriptBuffer.extend hf U (TranscriptBridge.extend hf old)
  have net := CircuitModel.Network.transfer D.toBinary.toReduction F₀ L₀ S₀
    (select := select) (P := protocol hf) e H.security H.compiledViews
    (CircuitSimulator.of_conclusion G₀ H)
  have logs := CircuitModel.Network.logged D.toBinary.toReduction F₀ L₀ S₀ (protocol hf)
    select (B := FixedExecution.sender) (FixedExecution.commitment hf).2.2.1 net.circuit
  obtain ⟨physical,external⟩ := ArrayNetwork.transfer_logged net logs
  refine ⟨D,H,read,CircuitHonest.argument hf D,CircuitResources.argument hf D,?_,
    ⟨select,net,logs,physical,external,TranscriptBuffer.public_network_buffers hf D.toBinary.toReduction
      U S₀ select⟩,buffers,schedule,log,clog⟩
  · exact CircuitModel.transfer D.toBinary.toReduction F₀ L₀ S₀ (protocol hf)
      H.security H.compiledViews (CircuitSimulator.of_conclusion G₀ H)

theorem argument {R : Relation} (old : RetainedView.Argument hf R) : Argument hf R := by
  obtain ⟨U⟩ := TranscriptBuffer.processor
  exact ⟨U,with_processor hf U old⟩

theorem argument_original {R : Relation} (h : Argument hf R) : RetainedView.Argument hf R := by
  obtain ⟨_,D,H,read,_⟩ := h
  exact ⟨D,H,read⟩

/--
For the specified family and relation, the circuit guarantees are
equivalent to the machine argument with retained verifier outputs.
-/
theorem argument_iff (R : Relation) : Argument hf R ↔ RetainedView.Argument hf R :=
  ⟨argument_original hf,argument hf⟩

/--
String correctness, hiding and binding with bounds on honest computation
and on the execution of each uniformly generated sender.
-/
def Strings (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  StringCommitment.Efficient P m ∧ StringCommitment.Correct P m ∧ StringHiding.Hiding P m ∧
  StringCommitment.Binding P m ∧ NandBinding P m ∧
  ∀ A : CircuitStringCommitment.Sender m, CircuitStringCommitment.NandUniform A →
    CircuitStringCommitment.Budget P A

/--
Bit commitments, string commitments and NP arguments for one protocol. The
string fields distinguish a generated length from a public length provided
to the participants.
-/
structure Result : Prop where
  efficient : FixedExecution.execution.uniformClassicalP (protocol hf)
  correct : PerfectlyCorrect (protocol hf)
  statistical : StatisticallyHiding FixedExecution.execution (protocol hf)
  binding : CollapseBinding FixedExecution.execution (protocol hf)
  honest : CircuitHonest.Honest (protocol hf)
  circuitHiding : StatisticallyHiding CircuitModel.execution (protocol hf)
  circuitBinding : CollapseBinding CircuitModel.execution (protocol hf)
  nandHiding : StatisticallyHiding CircuitModel.Network.execution (protocol hf)
  nandBinding : CollapseBinding CircuitModel.Network.execution (protocol hf)
  arrayHiding : StatisticallyHiding ArrayNetwork.execution (protocol hf)
  arrayBinding : CollapseBinding ArrayNetwork.execution (protocol hf)
  senderCost : CircuitResources.Senders (protocol hf)
  strings : ∀ m, NandGenerated m → Strings (protocol hf) m
  supplied : CircuitPublicLength.Supplied (protocol hf)
  arguments : ∀ R, IsNP R → Argument hf R

/--
Use the exact machine evaluator and circuit inversion bound to obtain
security for the protocol built by the machine theorem.
-/
theorem of_machine (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (security : OneWay f) :
    Result (Theorems.owf_of_total_evaluator M computes security.original) := by
  let h := Theorems.owf_of_total_evaluator M computes security.original
  obtain ⟨fast,correct,hide,bind,strings,args⟩ :=
    Theorems.commitments_and_zk M computes security.original
  refine ⟨fast,correct,hide,bind,CircuitHonest.honest h,hide,
    CircuitModel.binding bind,hide,(CircuitModel.Network.commitment h).2.2.2,
    hide,(ArrayNetwork.binding_iff _).mpr (CircuitModel.Network.commitment h).2.2.2,
    CircuitResources.senders h,?_,CircuitPublicLength.supplied h,
    fun R hR => argument h (args R hR)⟩
  intro m gen
  obtain ⟨eff,ok,hidden,bound⟩ := strings m (CircuitStringCommitment.nand_generated_iff.mp gen)
  exact ⟨eff,ok,hidden,bound,(CircuitStringCommitment.nand_binding_iff _ _).mpr bound,
    fun _ a => (CircuitStringCommitment.budget_and_binding h gen a).1⟩

/--
A NAND evaluator and hardness for fixed-wiring quantum inverters yield the
commitment and argument guarantees, including the simulator and
participant implementations.
-/
theorem security_from_gate_programs (h : OWF f) : Result h.secure := by
  obtain ⟨M,works⟩ := (CircuitInverter.evaluated_iff f).mp h.1
  exact of_machine M works h.2

theorem of_circuits (eval : Evaluated f) (hard : OneWay f) :
    Result (CircuitInverter.OWF.secure (f := f) ⟨eval,hard⟩) :=
  security_from_gate_programs ⟨eval,hard⟩

/-- The hypothesis can also quantify over mid-circuit measurements and
classical feedback. Measurement deferral preserves the entire output law. -/
theorem adaptive (h : CircuitAdaptiveInverter.OWF f) : Result h.secure :=
  security_from_gate_programs h.fixed

/-- All control is compiled into a single unitary gate list. -/
theorem basis (h : CircuitBasis.OWF f) : Result h.secure :=
  adaptive h.adaptive

/-- The two generators are polynomial-time multitape machines on unary
size. The evaluator takes x and the measured quantum circuit takes y. -/
theorem standard (h : CircuitStandard.OWF f) : Result h.secure :=
  basis h.basis

/-- The premise quantifies only over circuits that always measure a
full n-bit candidate. The evaluator takes just the n input bits. -/
theorem total (evaluate : CircuitStandard.Evaluated f)
    (hard : CircuitStandard.Hard f) :
    Result ((CircuitStandard.total_iff evaluate).mp hard) :=
  standard ⟨evaluate,hard.oneWay⟩

/--
Choose one online transcript processor before the function family,
relation, verifier or security parameter.
-/
theorem one_processor : ∃ U : TranscriptBuffer.Processor,
    ∀ {w : ℕ → ℕ} {g : FunctionFamily w} (h : CircuitStandard.OWF g),
      Result h.secure ∧ ∀ R, IsNP R → WithProcessor h.secure U R := by
  obtain ⟨U⟩ := TranscriptBuffer.processor
  exact ⟨U,fun h => ⟨standard h,fun R hR => with_processor h.secure U
    (argument_original h.secure ((standard h).arguments R hR))⟩⟩

end
end OwfCommit.GateProgramSecurity
