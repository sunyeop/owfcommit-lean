import V19ConstructProofEndpoint
import V19LastProofClose
import V19BootProofEndpoint

/-! The two graph interactions are implemented by the statement and witness machines of the given uniform reduction. -/
namespace OwfCommit.V19ConstructProofDirected

open ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19BridgeProofAvailable
open V19HonestProofTiming (Efficient)
open V19RoutineProofGrowth (Poly)
open V19TargetProofEndpoint (publicIndex code costs)
open V19TargetProofReflection (Responds target)
open V19PadProofNormalize (Secure normalized)
open V19EndProofDilation (native)
open V19InverterValidExecution (AverageCode)
open V19ConstructProofEndpoint (Responses Experiments argument)
open V19UniformDirectedCompiler (Compiler)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "F₀" => V19TargetProofPublic.base (V19TargetProofEndpoint.source hf)
local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "R₀" => native I₀ g₀
local notation "J₀" => V19UniformSender.interpreter
local notation "P₀" => V19PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => V19InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => V19RejectProofLink.generated I₀ g₀
  (V19CoherentProofCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "ideal₀" => V19BoundProofEndpoint.bound (I := I₀) (f := g₀)

variable (reply : Responses hf) (runs : Experiments hf)

include reply runs in
theorem argumentOfCompiler {R} (D : Compiler R) :
    V19TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction J₀
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀
      (V19MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time := by
  exact argument hf reply runs D.toBinary
    (V19BootProofEndpoint.begins (normalized hf).secure (code hf) (normalized hf).code D)
    (V19LastProofClose.closes D.toBinary.toReduction (normalized hf).secure (code hf)
      (normalized hf).code)

end

end OwfCommit.V19ConstructProofDirected
