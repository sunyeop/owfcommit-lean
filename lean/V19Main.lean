import V19FixedExecution
import V19NPReduction

/-! A single commitment protocol supports the arguments for all relations
with polynomially balanced, uniform circuit verification. -/
namespace OwfCommit.V19Main

open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19BridgeProofAvailable
open V19HonestProofTiming (Efficient)
open V19TargetProofEndpoint (publicIndex code costs)
open V19PadProofNormalize (Secure normalized)
open V19ConstructProofEndpoint (protocol)
open V19FixedExecution (execution)
open V19UniformDirectedCompiler (Compiler)
open V19NP (IsNP)

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 500000

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "J₀" => V19UniformSender.interpreter
local notation "P₀" => V19PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => V19InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => V19RejectProofLink.generated I₀ g₀
  (V19CoherentProofCore.source (normalized hf).secure (code hf) (normalized hf).code)

/-- Both reduction machines are in the conclusion. The prover and verifier
models and the simulator are the same as for directed Hamiltonian cycle. -/
def Argument (R : Relation) : Prop :=
  ∃ D : Compiler R,
    V19TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction J₀
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀
      (V19MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time

theorem argument (R : Relation) (hR : IsNP R) : Argument hf R := by
  obtain ⟨D⟩ := V19NP.compiler hR
  exact ⟨D,V19Complete.argument hf D⟩

theorem simultaneous :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) ∧
      ∀ R, IsNP R → Argument hf R := by
  obtain ⟨efficient,correct,hide,bind⟩ := V19FixedExecution.commitment hf
  exact ⟨efficient,correct,hide,bind,argument hf⟩

theorem main (length : ℕ → ℕ) :
    MainClaim (V19FairTapeMachine.original V19UniformInverter.backend length) execution ∧
    ∀ (g : FunctionFamily length) (h : Secure g) (R : Relation), IsNP R → Argument h R :=
  ⟨V19FixedExecution.mainClaim length,fun _ h => argument h⟩

end
end OwfCommit.V19Main
