import OwfCommit.Circuits.Participants.Sender
import OwfCommit.Circuits.Participants.Prover
import OwfCommit.Circuits.Participants.Verifier
import OwfCommit.Model.FixedExecution

/-! # Transport of the computational games to the independent controllers -/
namespace OwfCommit.CircuitModel

open ArgumentReduction RelationExecution NativeSenderOpening ClassicalInteraction
open SharedOpeningProgram (Program)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open HonestImplementationTiming (Efficient)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

def interpreter : Interpreter where
  Program := Controller
  circuit _ A n := A.denote.sender n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

/-- Equality of the opening test includes subnormalized rejection mass,
the witness label, the two challenge states and the final effect. -/
theorem opening_eq (A : Controller) (P : BitProtocol) (n : ℕ) :
    execution.openingTest P A n =
      FixedExecution.execution.openingTest P A.compile n := by
  change test (A.denote.sender n) P n _ = _
  rw [A.exact_interface,machine_sender _ P]
  rfl

theorem binding {P : BitProtocol} (h : CollapseBinding FixedExecution.execution P) :
    CollapseBinding execution P := by
  intro A
  have e : execution.openingTest P A = FixedExecution.execution.openingTest P
      (Controller.compile A) := funext (opening_eq A P)
  rw [e]
  exact h (Controller.compile A)

theorem commitment {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) := by
  obtain ⟨fast,correct,hide,bind⟩ := FixedExecution.commitment hf
  exact ⟨fast,correct,hide,binding bind⟩

structure Prover (R : Relation) where
  control : Controller
  falseOnly : control.denote.FalseOnly R

variable {R : Relation} {K : ReductionModel}

theorem false_iff (A : Controller) (R : Relation) :
    A.denote.FalseOnly R ↔ (machine A.compile).FalseOnly R := by rw [A.exact_interface]

def Prover.compile (B : Prover R) : Program R :=
  asProgram B.control.compile ((false_iff _ _).mp B.falseOnly)

def Prover.strategy (B : Prover R) : Strategy R := B.control.denote.strategy B.falseOnly

theorem strategy_congr {A B : Interface} (h : A = B) (a : A.FalseOnly R)
    (b : B.FalseOnly R) : A.strategy a = B.strategy b := by
  cases h
  rfl

theorem Prover.exact (B : Prover R) :
    B.strategy = graphStrategy R B.compile := by
  rw [Prover.strategy,Prover.compile,← strategy_eq]
  exact strategy_congr B.control.exact_interface _ _

variable (D : WitnessPreservingReduction K R) (P : BitProtocol)

def Sound : Prop :=
  ∀ B : Prover R, Negligible (fun n => falseExperiment D P B.strategy n true)

variable {Hist : ℕ → Type} (codec : ∀ n, CompactOpening.Codec (Hist n))

theorem experiment_eq (B : Prover R) :
    falseExperiment D P B.strategy =
      (CompactGraph.falseRuns codec (installed R).machines WireSoundness.verifier).experiment
        D P B.compile := by
  rw [B.exact]
  have eq := false_experiment_eq D P codec B.control.compile ((false_iff _ _).mp B.falseOnly)
  rw [strategy_eq] at eq
  exact eq

theorem sound (old : ∀ M : Program R, Negligible (fun n =>
    (CompactGraph.falseRuns codec (installed R).machines WireSoundness.verifier).experiment
      D P M n true)) : Sound D P := by
  intro B
  rw [experiment_eq D P codec B]
  exact old B.compile

end
end OwfCommit.CircuitModel
