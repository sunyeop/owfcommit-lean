import OwfCommit.Circuits.Adaptive.Buffer
import OwfCommit.Circuits.Adaptive.Prover
import OwfCommit.Circuits.Adaptive.Graph
import OwfCommit.Circuits.Adaptive.GraphCost
import OwfCommit.Circuits.Adaptive.SourceCost
import OwfCommit.Circuits.Adaptive.Verifier
import OwfCommit.Circuits.Interactions.ContinuationWatch

/-!
# The same reduction on native adaptive sources

The statement, witness, private state and reference all pass through
the same reduction as for the generated NAND controller. Separate
certificates count the measured program and its physical implementation.
-/
namespace OwfCommit.UniformCircuitSecurity

open ArgumentReduction
open FrontierCircuit (Device)
open AdaptiveVerifier (Family views programs compact select Logged Security)
open CircuitAdaptiveSource (Prover runs)
open UniformDirectedCompiler (Compiler)
open TranscriptBuffer (Processor Buffers Scheduled)
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option maxRecDepth 3350
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} (C : Compiler R) (P : BitProtocol) (U : Processor)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (s : Device → Hardware)

local notation "D₀" => C.toBinary.toReduction

structure Adaptive : Prop where
  security : Security D₀ S s P
  measured : ArgumentSecurity D₀ (runs R) (views D₀ S s) P
  interactive : ArgumentSecurity D₀ (CircuitAdaptiveGraph.runs R) (views D₀ S s) P
  interactions : ∀ A : CircuitAdaptiveGraph.Prover R, A.Efficient D₀ P ∧
    Device.ProverCost D₀ P A.target ∧
    (CircuitAdaptiveGraph.runs R).experiment D₀ P A =
      (Device.runs R).experiment D₀ P A.target
  provers : ∀ A : Prover R, A.source.Cost ∧ Device.ProverCost D₀ P A.target ∧
    (runs R).experiment D₀ P A = (Device.runs R).experiment D₀ P A.target
  verifiers : ∀ A : Family, A.Cost C P ∧ Device.VerifierCost C P A.target
  logs : Logged D₀ F L S P s
  memory : Buffers D₀ P U F L (compact F L) (fun A => S (select s A))
  paths : ∀ A : Family, Scheduled D₀ programs A P U

theorem adaptive {d : ℕ → ℕ} {f : FunctionFamily d} (h : Secure f)
    (old : Device.Security D₀ S (protocol h) s) :
    Adaptive C (protocol h) U F L S s := by
  have g := AdaptiveVerifier.transfer D₀ S s (protocol h) old
  have r := StringCommitment.length_poly (StringCommitment.public_protocol h).rounds
  exact ⟨g,CircuitAdaptiveSource.argument D₀ _ S s g,
    CircuitAdaptiveGraph.argument D₀ _ S s g,
    fun A => ⟨A.efficient D₀ _ r,Device.prover_cost h D₀ A.target,A.experiment D₀ _⟩,
    fun A => ⟨A.source.cost,A.efficient D₀ h⟩,
    fun A => (A.source_and_target h C).2.2,
    AdaptiveVerifier.logged D₀ F L S (protocol h) s
      (U := FixedExecution.sender) (FixedExecution.commitment h).2.2.1 old,
    AdaptiveVerifier.buffers D₀ F L S s h U,
    AdaptiveVerifier.scheduled D₀ h U⟩

end
end OwfCommit.UniformCircuitSecurity
