import OwfCommit.Circuits.Frontier.Ports
import OwfCommit.Circuits.Turing.MathlibTM
import OwfCommit.Circuits.Turing.TMReverseSecurity

/-!
# TM0-generated classical controllers with Frontier quantum memory

A single generator writes the two NAND layouts on unary size. The first
takes the bounded input packet. The second observes classical measurement
bits only. The quantum register outside the measured suffix survives the
call. All later uses of the controller go through this same interface.
-/
namespace OwfCommit.FrontierCircuit

open ArgumentReduction RelationExecution NativeSenderOpening
open CircuitModel (Network Interface Strategy graphStrategy NandProver family falseExperiment)
open UniformTuringMachine (PortLayout Polynomial description)
open SharedOpeningProgram (Hardware Program)
open UniformWordMachine (Result)
open HonestImplementationTiming (Efficient)
open WordAlgorithmGrowth (Poly)
open StackProgramUnary (ones)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000
set_option maxRecDepth 2600

structure Device where
  gates : PortLayout
  reader : PortLayout
  generated : Polynomial id ones (description gates reader)

namespace Device

variable (A : Device)

def packet (n : ℕ) (w : Message) := (A.gates.run n w).map Result.output

def denote : Interface where
  cap := A.reader.limit
  source n := Ports.boot (A.gates.limit n)
    (A.packet n (SharedOpeningProgram.Query.source n).encode)
  load n d w := Ports.call (A.gates.limit n) d (A.packet n w)
  read n w := (((A.reader.run n (true::w)).map Result.output).getD []).take (A.reader.limit n)
  bound _ _ := List.length_take_le _ _

theorem denote_eq : A.denote = UniformTuringMachine.interface A.gates A.reader := by
  simp only [denote,UniformTuringMachine.interface,Ports.boot_eq,Ports.call_eq,packet]

def ofNetwork (B : Network) : Device := ⟨_,_,UniformTuringMachine.generated B⟩

theorem realize (B : Network) : (ofNetwork B).denote = B.denote :=
  (ofNetwork B).denote_eq

theorem represented : ∃ N : Network, ofNetwork N = A := by
  obtain ⟨G,R,h⟩ := A
  obtain ⟨N,rfl,rfl⟩ := (UniformTuringMachine.network_iff G R).mp h
  exact ⟨N,rfl⟩

def network : Network := A.represented.choose

theorem network_eq : A.network.denote = A.denote := by
  rw [← realize A.network,show ofNetwork A.network = A from A.represented.choose_spec]

theorem interface_iff (I : Interface) :
    (∃ B : Device, B.denote = I) ↔ ∃ N : Network, N.denote = I :=
  ⟨fun ⟨B,h⟩ => ⟨B.network,B.network_eq.trans h⟩,
   fun ⟨N,h⟩ => ⟨ofNetwork N,(realize N).trans h⟩⟩

theorem hardware (M : Hardware) :
    (ofNetwork (Network.ofHardware M)).denote = CircuitModel.machine M :=
  (realize _).trans (Network.hardware_eq M)

def interpreter : Interpreter where
  Program := Device
  circuit _ B n := B.denote.sender n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

theorem opening_eq {B : Network} (same : A.denote = B.denote) (P : BitProtocol) (n : ℕ) :
    execution.openingTest P A n = Network.execution.openingTest P B n := by
  change test (A.denote.sender n) P n _ = test (B.denote.sender n) P n _
  rw [same]

theorem binding_iff (P : BitProtocol) :
    CollapseBinding execution P ↔ CollapseBinding Network.execution P := by
  constructor
  · intro bound N
    rw [← funext ((ofNetwork N).opening_eq (realize N) P)]
    exact bound (ofNetwork N)
  · intro bound B
    rw [funext (B.opening_eq B.network_eq.symm P)]
    exact bound B.network

theorem binding_machine_iff (P : BitProtocol) (rounds : Poly id P.rounds) :
    CollapseBinding execution P ↔ CollapseBinding FixedExecution.execution P :=
  (binding_iff P).trans (Network.binding_iff P rounds)

theorem sender (P : BitProtocol) (rounds : Poly id P.rounds) :
    ∃ M : Hardware, ∀ n (live : Transcript → Bool),
      let circuit := A.denote.sender n
      let old := SenderMachine.interpreter.circuit P M n
      CircuitModel.BitPrefix.law circuit P n live = CircuitModel.BitPrefix.law old P n live ∧
      (∀ b, OpeningMixture.score (test circuit P n live) P n b =
        OpeningMixture.score (test old P n live) P n b) ∧
      (test circuit P n live).signedGap P n = (test old P n live).signedGap P n := by
  rw [A.denote_eq]
  exact UniformTuringMachine.sender P rounds A.generated

structure FalseProver (R : Relation) where
  device : Device
  falseOnly : device.denote.FalseOnly R

variable {K : ReductionModel} {R : Relation}

def FalseProver.strategy (B : FalseProver R) : Strategy R :=
  B.device.denote.strategy B.falseOnly

theorem false_strategy_iff (T : Strategy R) :
    (∃ B : FalseProver R, B.strategy = T) ↔ ∃ M : Program R, graphStrategy R M = T := by
  rw [← UniformTuringMachine.prover_iff]
  constructor
  · rintro ⟨⟨B,h⟩,rfl⟩
    refine ⟨B.gates,B.reader,B.generated,?_⟩
    rw [← B.denote_eq]
    exact ⟨h,rfl⟩
  · rintro ⟨G,R',p,h,rfl⟩
    let B : Device := ⟨G,R',p⟩
    have a : ∃ hB : B.denote.FalseOnly R, B.denote.strategy hB =
        (UniformTuringMachine.interface G R').strategy h := by
      rw [B.denote_eq]
      exact ⟨h,rfl⟩
    obtain ⟨b,e⟩ := a
    exact ⟨⟨B,b⟩,e⟩

def runs (R : Relation) : FalseRuns R :=
  (family (FalseProver.strategy (R := R))).machines.falseRuns WireSoundness.verifier

variable (D : WitnessPreservingReduction K R) (P : BitProtocol)

theorem runs_eq (B : FalseProver R) :
    (runs R).experiment D P B = falseExperiment D P B.strategy := rfl

theorem experiments (p : ℕ → PMF Bool) :
    (∃ B : FalseProver R, (runs R).experiment D P B = p) ↔
      ∃ N : NandProver R, (NandProver.runs R).experiment D P N = p := by
  have eq (T : Strategy R) : (∃ B : FalseProver R, B.strategy = T) ↔
      ∃ N : NandProver R, N.strategy = T :=
    (false_strategy_iff T).trans (NandProver.strategy_iff T).symm
  constructor
  · rintro ⟨B,rfl⟩
    obtain ⟨N,e⟩ := (eq _).mp ⟨B,rfl⟩
    exact ⟨N,by rw [NandProver.runs_eq,runs_eq,e]⟩
  · rintro ⟨N,rfl⟩
    obtain ⟨B,e⟩ := (eq _).mpr ⟨N,rfl⟩
    exact ⟨B,by rw [NandProver.runs_eq,runs_eq,e]⟩

theorem sound_iff :
    (∀ B : FalseProver R, Negligible (fun n => (runs R).experiment D P B n true)) ↔
    (∀ N : NandProver R, Negligible (fun n => (NandProver.runs R).experiment D P N n true)) := by
  constructor
  · intro h N
    obtain ⟨B,e⟩ := (experiments D P _).mpr ⟨N,rfl⟩
    rw [← e]
    exact h B
  · intro h B
    obtain ⟨N,e⟩ := (experiments D P _).mp ⟨B,rfl⟩
    rw [← e]
    exact h N

end Device
end
end OwfCommit.FrontierCircuit
