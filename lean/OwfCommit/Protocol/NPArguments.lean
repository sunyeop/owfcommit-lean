import OwfCommit.Model.FixedExecution
import OwfCommit.Arguments.Reduction.NPReduction

/-!
# From uniform verification circuits to statistical zero knowledge

A polynomial witness bound and a uniform verification circuit determine a reduction to
directed Hamiltonian cycle. The statement and witness maps use distinct classical
programs. The commitment is fixed independently of the relation.
-/
namespace OwfCommit.NPArguments

open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open ArgumentImplementationAvailable
open HonestImplementationTiming (Efficient)
open TargetReductionEndpoint (publicIndex code costs)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open FixedExecution (execution)
open UniformDirectedCompiler (Compiler)
open CircuitNP (IsNP)

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 500000

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "J₀" => SenderMachine.interpreter
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)

/-- The conclusion includes the reduction programs, bounds on the honest parties' running
times, perfect completeness, computational soundness and a polynomial-time statistical
simulator. Simulation includes the verifier's auxiliary register and the untouched
reference. -/
def Argument (R : Relation) : Prop :=
  ∃ D : Compiler R,
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction J₀
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀
      (MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time

/-- Compile the verification circuit to a graph reduction and apply the argument for a
uniform compiler. -/
theorem argument_of_verifier (R : Relation) (hR : IsNP R) : Argument hf R := by
  obtain ⟨D⟩ := CircuitNP.compiler_of_isNP hR
  exact ⟨D,ProtocolSecurity.argument_of_compiler hf D⟩

/-- Prove security of the commitment and obtain an argument using it for every relation with
uniform verification circuits. -/
theorem commitment_and_arguments :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) ∧
      ∀ R, IsNP R → Argument hf R := by
  obtain ⟨efficient,correct,hide,bind⟩ := FixedExecution.commitment hf
  exact ⟨efficient,correct,hide,bind,argument_of_verifier hf⟩

/-- Fix the inverter and commitment models at each output width. Each one-way function
family in this model gives the commitment guarantee and the NP argument for all
qualifying relations. -/
theorem security_of_one_wayness (length : ℕ → ℕ) :
    MainClaim (FairTapeMachine.original UniformInverter.backend length) execution ∧
    ∀ (g : FunctionFamily length) (h : Secure g) (R : Relation), IsNP R → Argument h R :=
  ⟨FixedExecution.commitment_of_one_wayness length,fun _ h => argument_of_verifier h⟩

end
end OwfCommit.NPArguments
