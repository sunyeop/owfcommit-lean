import V19ConstructProofResponses
import V19ConstructProofDirected
import V19CampaignProofEndpoint
import V19DirectedIdentityCompiler

/-! The commitment and statistical zero-knowledge argument from the public one-way function hypothesis. The two physical reductions use the same interpreter and normalized function. -/
namespace OwfCommit.V19Complete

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
open V19ConstructProofEndpoint (Experiments protocol honest)
open V19UniformDirectedCompiler (Compiler)
open V19ConstructProofResponses (responses)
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

local notation "sem" => V19NativePreparedCommitment.semantics (I := I₀) (f := g₀) J₀ Efficient

/-- A common finite program is constructed at every requested accuracy. -/
theorem experiments : Experiments hf := by
  intro u sign k a
  exact V19CampaignProofEndpoint.average (normalized hf).secure (code hf)
    (normalized hf).code ideal₀ ⟨u,sign,k,a⟩

theorem binding : CollapseBinding (sem).execution (protocol hf) :=
  V19ConstructProofEndpoint.binding hf (responses hf) (experiments hf)

/-- The three security and correctness properties and honest efficiency on the public wires. -/
theorem wire :
    Efficient (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
    StatisticallyHiding (sem).execution (protocol hf) ∧
    CollapseBinding (sem).execution (protocol hf) :=
  ⟨(honest hf).1, (honest hf).2.1, (honest hf).2.2 sem, binding hf⟩

/-- The same protocol with its compact public transcript encoding. -/
theorem commitment : Efficient (protocol hf) ∧ V19TrafficArgument.Commitment I₀ g₀ J₀ :=
  V19ConstructProofEndpoint.commitment hf (responses hf) (experiments hf)

/-- A time-bounded statistical zero-knowledge argument for each supplied uniform
witness-preserving compiler to directed Hamiltonian cycle. -/
theorem argument {R} (D : Compiler R) :
    V19TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction J₀
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀
      (V19MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time :=
  V19ConstructProofDirected.argumentOfCompiler hf (responses hf) (experiments hf) D

local notation "dh" => V19DirectedIdentityCompiler.compiler

/-- The directed Hamiltonian cycle instantiation needs no compiler input. -/
theorem hamiltonian :
    V19TrafficArgument.Conclusion (I := I₀) (f := g₀) (dh).toBinary.toReduction J₀
      (V19NPGenerator.install (uniformFamily DirectedHamiltonian.relation) uniformGenerators) Efficient
      (HonestArgumentCost.clocks (dh).toBinary.toReduction (costs hf)) N₀
      (V19MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock (dh).toBinary.toReduction (G₀).clock).time :=
  argument hf dh

end

end OwfCommit.V19Complete
