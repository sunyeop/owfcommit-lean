import OwfCommit.Circuits.Turing.TMReverseApplications

/-!
# Security games for the multitape-generated arrays

The generator witness is changed once for the whole family. This
preserves every component of the sender's test. The graph strategy
includes its false-instance sampler and its initial classical state.
-/
namespace OwfCommit.CircuitTMReverse.ArrayNetwork

open ArgumentReduction RelationExecution NativeSenderOpening
open CircuitModel (Network NandProver Strategy graphStrategy family falseExperiment)
open SharedOpeningProgram (Program)
open HonestImplementationTiming (Efficient)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500

def toNetwork (A : ArrayNetwork) : Network := A.represented.choose

@[simp] theorem of_toNetwork (A : ArrayNetwork) : ofNetwork A.toNetwork = A :=
  A.represented.choose_spec

theorem denote_toNetwork (A : ArrayNetwork) : A.toNetwork.denote = A.denote :=
  congrArg denote (of_toNetwork A)

def interpreter : Interpreter where
  Program := ArrayNetwork
  circuit _ A n := A.denote.sender n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

theorem opening_eq (P : BitProtocol) (A : ArrayNetwork) (n : ℕ) :
    execution.openingTest P A n =
      Network.execution.openingTest P A.toNetwork n := by
  change test (A.denote.sender n) P n _ = test (A.toNetwork.denote.sender n) P n _
  rw [denote_toNetwork]

theorem binding_iff (P : BitProtocol) :
    CollapseBinding execution P ↔ CollapseBinding Network.execution P := by
  constructor
  · exact fun bound N => bound (ofNetwork N)
  · intro bound A
    rw [funext (opening_eq P A)]
    exact bound A.toNetwork

theorem binding_machine_iff (P : BitProtocol) (rounds : Poly id P.rounds) :
    CollapseBinding execution P ↔ CollapseBinding FixedExecution.execution P :=
  (binding_iff P).trans (Network.binding_iff P rounds)

theorem commitment {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) := by
  obtain ⟨fast,ok,hide,bind⟩ := Network.commitment hf
  exact ⟨fast,ok,hide,(binding_iff _).mpr bind⟩

structure FalseProver (R : Relation) where
  network : ArrayNetwork
  falseOnly : network.denote.FalseOnly R

variable {K : ReductionModel} {R : Relation}

def FalseProver.strategy (A : FalseProver R) : Strategy R :=
  A.network.denote.strategy A.falseOnly

theorem false_strategy_iff (T : Strategy R) :
    (∃ A : FalseProver R, A.strategy = T) ↔ ∃ M : Program R, graphStrategy R M = T := by
  rw [← prover_iff]
  exact ⟨fun ⟨A,h⟩ => ⟨A.network,A.falseOnly,h⟩,fun ⟨B,h,e⟩ => ⟨⟨B,h⟩,e⟩⟩

def runs (R : Relation) : FalseRuns R :=
  (family (FalseProver.strategy (R := R))).machines.falseRuns WireSoundness.verifier

variable (D : WitnessPreservingReduction K R) (P : BitProtocol)

theorem runs_eq (A : FalseProver R) :
    (runs R).experiment D P A = falseExperiment D P A.strategy := rfl

theorem experiments (p : ℕ → PMF Bool) :
    (∃ A : FalseProver R, (runs R).experiment D P A = p) ↔
      ∃ N : NandProver R, (NandProver.runs R).experiment D P N = p := by
  have eq (T : Strategy R) : (∃ A : FalseProver R, A.strategy = T) ↔
      ∃ N : NandProver R, N.strategy = T :=
    (false_strategy_iff T).trans (NandProver.strategy_iff T).symm
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨N,e⟩ := (eq _).mp ⟨A,rfl⟩
    exact ⟨N,by rw [NandProver.runs_eq,runs_eq,e]⟩
  · rintro ⟨N,rfl⟩
    obtain ⟨A,e⟩ := (eq _).mpr ⟨N,rfl⟩
    exact ⟨A,by rw [NandProver.runs_eq,runs_eq,e]⟩

theorem sound_iff :
    (∀ A : FalseProver R, Negligible (fun n => (runs R).experiment D P A n true)) ↔
    (∀ N : NandProver R, Negligible (fun n => (NandProver.runs R).experiment D P N n true)) := by
  constructor
  · intro h N
    obtain ⟨A,e⟩ := (experiments D P _).mpr ⟨N,rfl⟩
    rw [← e]
    exact h A
  · intro h A
    obtain ⟨N,e⟩ := (experiments D P _).mp ⟨A,rfl⟩
    rw [← e]
    exact h N

end
end OwfCommit.CircuitTMReverse.ArrayNetwork
