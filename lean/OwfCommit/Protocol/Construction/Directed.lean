import OwfCommit.Protocol.Construction.Endpoint
import OwfCommit.Opening.TerminalCircuit.Close
import OwfCommit.Arguments.Initialization.Endpoint

/-!
# Applying the graph argument to a uniform directed reduction

The statement and witness machines of the compiler determine the binary reduction and
the clocks for both honest parties. The measured generator and graph verifier determine
the two security experiments.
-/
namespace OwfCommit.ProtocolConstructionDirected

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
open ProtocolConstructionEndpoint (Responses Experiments argument)
open UniformDirectedCompiler (Compiler)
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

variable (reply : Responses hf) (runs : Experiments hf)

include reply runs in
/-- For any uniform directed compiler, the response and averaging programs yield the
argument guarantees for its original relation and the chosen bit protocol. -/
theorem argumentOfCompiler {R} (D : Compiler R) :
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction J₀
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀
      (MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time := by
  exact argument hf reply runs D.toBinary
    (ProverInitializationEndpoint.begins (normalized hf).secure (code hf) (normalized hf).code D)
    (TerminalCircuitClose.closes D.toBinary.toReduction (normalized hf).secure (code hf)
      (normalized hf).code)

end

end OwfCommit.ProtocolConstructionDirected
