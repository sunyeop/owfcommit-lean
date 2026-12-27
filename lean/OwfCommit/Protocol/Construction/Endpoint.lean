import OwfCommit.Arguments.Implementation.Endpoint
import OwfCommit.Simulation.Coherent.Normalized
import OwfCommit.Hashing.TargetReduction.Reflection
import OwfCommit.Extraction.SenderMemory.Dilation

/-!
# The bit protocol and its role in the graph argument

The public hash index and normalized function determine the bit protocol. The binding
proof uses a realization of the distinguishing instrument and uniform implementations of
averaged experiments. Honest execution and simulation can be analyzed independently of
those implementations.
-/
namespace OwfCommit.ProtocolConstructionEndpoint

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

/-- The bit protocol built from the public hash index and the normalized function. -/
def protocol : BitProtocol := P₀

/-- Honest execution is efficient and perfectly correct. Hiding applies to the unrestricted
receiver independently of the choice of sender semantics. -/
theorem honest_efficiency_correctness_hiding : Efficient (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
    ∀ B : SenderSemantics, StatisticallyHiding B.execution (protocol hf) :=
  TargetReductionEndpoint.honest hf

/-- Given the binary graph reduction, obtain statistical simulation of the verifier's view
and a polynomial running-time bound. -/
theorem statistical_simulator {R} (front : DirectedHamiltonian.BinaryCompiler R) :
    SourceSimulator.SecureWith (R := R)
      (TrafficArgument.views I₀ g₀ front.toReduction N₀
        (MeasuredBranchSimulator.rounds P₀ G₀)) (protocol hf) id ∧
    SourceSimulator.Polynomial id (SourceSimulator.registerClock front.toReduction (G₀).clock).time :=
  CoherentSimulationNormalized.simulator I₀ hf (code hf) front

/-- The two comparisons use the same implementation of the distinguishing instrument. -/
def Responses : Prop := Responds hf R₀

/-- Program specification for the average over public choices at fixed sender, sign and
accuracy parameters. -/
abbrev Experiment (u : SenderMachine.Program) (sign : Bool) (k a : ℕ) :=
  AverageCode I₀ g₀ J₀ R₀ ideal₀ (TapeSimulationClosure.explicit (normalized hf).width) u sign k a

/-- A program exists for every sender, sign and pair of accuracy parameters. The program
chosen for these parameters acts at all input lengths. -/
def Experiments : Prop := ∀ u sign k a, Nonempty (Experiment hf u sign k a)

variable (reply : Responses hf) (runs : Experiments hf)

local notation "sem" => NativePreparedCommitment.semantics (I := I₀) (f := g₀) J₀ Efficient

include reply runs in
/-- Use the response and averaging programs to prove collapse-binding against the uniform
sender under the public stopping rule. -/
theorem binding : CollapseBinding (sem).execution (protocol hf) := by
  have hash := (HonestImplementationWidth.hash_sizes (code hf)).2.1
  exact (InverterValidExecution.commitment I₀ g₀ J₀ R₀ ideal₀
    (TapeSimulationClosure.fair _) hash (TapeSimulationClosure.security (normalized hf).secure)
    RepairBoundEndpoint.estimates (honest_efficiency_correctness_hiding hf).1
    (TapeSimulationClosure.includeTarget (target hf R₀ reply))
    (fun u sign k a => Classical.choice (runs u sign k a))).2.2.2

open private OwfCommit.TrafficArgument.compactOfNative from OwfCommit.Protocol.Traffic.TrafficArgument

include reply runs in
/-- Transport the guarantees for the stopped protocol to its compact transcript
representation. -/
theorem commitment : Efficient (protocol hf) ∧ TrafficArgument.Commitment I₀ g₀ J₀ := by
  obtain ⟨fast,correct,hide⟩ := honest_efficiency_correctness_hiding hf
  exact ⟨fast,OwfCommit.TrafficArgument.compactOfNative I₀ g₀ J₀ (efficient := Efficient)
    correct (hide sem) (binding hf reply runs)⟩

include reply runs in
/-- Use the public reduction, opening programs and measured simulator to prove the argument
guarantees for the original relation. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (first : ∀ A, Begins front.toReduction (I₀).wire g₀ A)
    (last : ∀ A t, Closes front.toReduction (I₀).wire g₀ A t) :
    TrafficArgument.Conclusion (I := I₀) (f := g₀) front.toReduction J₀
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (costs hf)) N₀
      (MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock front.toReduction (G₀).clock).time := by
  have index : Poly id (I₀).length := (HonestImplementationWidth.hash_sizes (code hf)).1
  have hash : Poly id (F₀).input := (HonestImplementationWidth.hash_sizes (code hf)).2.1
  obtain ⟨fast,correct,hide⟩ := honest_efficiency_correctness_hiding hf
  have transfer := reduction front.toReduction (I₀).wire g₀ (index.add hash) hash
    (HonestImplementationWidth.polynomial (normalized hf).code) first last
  exact MeasuredArgument.argumentFromCommitment I₀ g₀ J₀ hash front (normalized hf).secure.outputLength
    fast correct (hide sem) (binding hf reply runs) index (costs hf)
    (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      J₀ (I₀).wire g₀ Efficient) _ _ _ _ ((G₀).sourceClock_polynomial front.toReduction)
    (fun hidden => MeasuredBranchSimulator.guarantee _ G₀ hidden
      (CoherentSimulationCore.measured (normalized hf).secure (code hf) (normalized hf).code))

end

end OwfCommit.ProtocolConstructionEndpoint
