import OwfCommit.Protocol.Construction.Responses
import OwfCommit.Protocol.Construction.Directed
import OwfCommit.Recording.Construction.Endpoint
import OwfCommit.Arguments.Reduction.DirectedIdentityCompiler

/-!
# Commitment and statistical zero knowledge in the uniform sender model

The binding reduction and the argument use the same normalized function and sender
interpreter. The compiler that maps an NP statement and its witness to a directed graph
and a cycle enters only in the argument.
-/
namespace OwfCommit.ProtocolSecurity

open ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open ArgumentImplementationAvailable
open HonestImplementationTiming (Efficient)
open WordAlgorithmGrowth (Poly)
open TargetReductionEndpoint (publicIndex code costs)
open TargetReductionReflection (Responds target)
open LengthNormalization (Secure normalized)
open SenderMemoryDilation (native)
open InverterValidExecution (AverageCode)
open ProtocolConstructionEndpoint (Experiments protocol honest_efficiency_correctness_hiding)
open UniformDirectedCompiler (Compiler)
open ProtocolConstructionResponses (responses)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "F₀" => TargetReductionPublic.base (TargetReductionEndpoint.source hf)
local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "R₀" => native I₀ g₀
local notation "J₀" => SenderMachine.interpreter
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "ideal₀" => ExtractionBoundEndpoint.bound (I := I₀) (f := g₀)

local notation "sem" => NativePreparedCommitment.semantics (I := I₀) (f := g₀) J₀ Efficient

/-- For every choice of sender, sign and accuracy parameters, construct a finite program
realizing the required average over public choices. -/
theorem uniform_experiments : Experiments hf := by
  intro u sign k a
  exact RecorderConstructionEndpoint.average (normalized hf).secure (code hf)
    (normalized hf).code ideal₀ ⟨u,sign,k,a⟩

/-- Combine the responses of the distinguishing instrument with the implemented average to
prove collapse-binding of the stopped protocol. -/
theorem collapse_binding : CollapseBinding (sem).execution (protocol hf) :=
  ProtocolConstructionEndpoint.binding hf (responses hf) (uniform_experiments hf)

/-- The public exchanges have efficient honest execution, perfect correctness, statistical
hiding and collapse-binding. -/
theorem wire_commitment :
    Efficient (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
    StatisticallyHiding (sem).execution (protocol hf) ∧
    CollapseBinding (sem).execution (protocol hf) :=
  ⟨(honest_efficiency_correctness_hiding hf).1, (honest_efficiency_correctness_hiding hf).2.1, (honest_efficiency_correctness_hiding hf).2.2 sem, collapse_binding hf⟩

/-- The compact transcript encoding preserves the security guarantees for the same protocol. -/
theorem compact_commitment : Efficient (protocol hf) ∧ TrafficArgument.Commitment I₀ g₀ J₀ :=
  ProtocolConstructionEndpoint.commitment hf (responses hf) (uniform_experiments hf)

/-- For each uniform witness-preserving compiler to directed Hamiltonian cycle, build a
statistical zero-knowledge argument with bounds on the honest and simulator running
times. -/
theorem argument_of_compiler {R} (D : Compiler R) :
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction J₀
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀
      (MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time :=
  ProtocolConstructionDirected.argumentOfCompiler hf (responses hf) (uniform_experiments hf) D

local notation "dh" => DirectedIdentityCompiler.compiler

/-- Use the identity compiler for the directed Hamiltonian cycle relation. -/
theorem directed_hamiltonian_argument :
    TrafficArgument.Conclusion (I := I₀) (f := g₀) (dh).toBinary.toReduction J₀
      (NPGenerator.install (uniformFamily DirectedHamiltonian.relation) uniformGenerators) Efficient
      (HonestArgumentCost.clocks (dh).toBinary.toReduction (costs hf)) N₀
      (MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock (dh).toBinary.toReduction (G₀).clock).time :=
  argument_of_compiler hf dh

end

end OwfCommit.ProtocolSecurity
