import V19BridgeProofEndpoint
import V19CoherentProofNormalized
import V19TargetProofReflection
import V19EndProofDilation

/-! Fix both the public hash and the physical reflection. The honest protocol and the generated simulator require no further cryptographic premises. -/
namespace OwfCommit.V19ConstructProofEndpoint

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

def protocol : BitProtocol := P₀

theorem honest : Efficient (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
    ∀ B : SenderSemantics, StatisticallyHiding B.execution (protocol hf) :=
  V19TargetProofEndpoint.honest hf

theorem simulator {R} (front : DirectedHamiltonian.BinaryCompiler R) :
    SourceSimulator.SecureWith (R := R)
      (V19TrafficArgument.views I₀ g₀ front.toReduction N₀
        (V19MeasuredBranchSimulator.rounds P₀ G₀)) (protocol hf) id ∧
    SourceSimulator.Polynomial id (SourceSimulator.registerClock front.toReduction (G₀).clock).time :=
  V19CoherentProofNormalized.simulator I₀ hf (code hf) front

/-- Both comparisons use the same explicit realization of the distinguishing instrument. -/
def Responses : Prop := Responds hf R₀

abbrev Experiment (u : V19UniformSender.Program) (sign : Bool) (k a : ℕ) :=
  AverageCode I₀ g₀ J₀ R₀ ideal₀ (V19TapeProofClosure.explicit (normalized hf).width) u sign k a

def Experiments : Prop := ∀ u sign k a, Nonempty (Experiment hf u sign k a)

variable (reply : Responses hf) (runs : Experiments hf)

local notation "sem" => V19NativePreparedCommitment.semantics (I := I₀) (f := g₀) J₀ Efficient

include reply runs in
theorem binding : CollapseBinding (sem).execution (protocol hf) := by
  have hash := (V19HonestProofWidth.hash_sizes (code hf)).2.1
  exact (V19InverterValidExecution.commitment I₀ g₀ J₀ R₀ ideal₀
    (V19TapeProofClosure.fair _) hash (V19TapeProofClosure.security (normalized hf).secure)
    V19RepairProofEndpoint.estimates (honest hf).1
    (V19TapeProofClosure.includeTarget (target hf R₀ reply))
    (fun u sign k a => Classical.choice (runs u sign k a))).2.2.2

open private OwfCommit.V19TrafficArgument.compactOfNative from V19TrafficArgument

include reply runs in
theorem commitment : Efficient (protocol hf) ∧ V19TrafficArgument.Commitment I₀ g₀ J₀ := by
  obtain ⟨fast,correct,hide⟩ := honest hf
  exact ⟨fast,OwfCommit.V19TrafficArgument.compactOfNative I₀ g₀ J₀ (efficient := Efficient)
    correct (hide sem) (binding hf reply runs)⟩

include reply runs in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (first : ∀ A, Begins front.toReduction (I₀).wire g₀ A)
    (last : ∀ A t, Closes front.toReduction (I₀).wire g₀ A t) :
    V19TrafficArgument.Conclusion (I := I₀) (f := g₀) front.toReduction J₀
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (costs hf)) N₀
      (V19MeasuredBranchSimulator.rounds P₀ G₀)
      (SourceSimulator.registerClock front.toReduction (G₀).clock).time := by
  have index : Poly id (I₀).length := (V19HonestProofWidth.hash_sizes (code hf)).1
  have hash : Poly id (F₀).input := (V19HonestProofWidth.hash_sizes (code hf)).2.1
  obtain ⟨fast,correct,hide⟩ := honest hf
  have transfer := reduction front.toReduction (I₀).wire g₀ (index.add hash) hash
    (V19HonestProofWidth.polynomial (normalized hf).code) first last
  exact V19MeasuredArgument.argumentFromCommitment I₀ g₀ J₀ hash front (normalized hf).secure.outputLength
    fast correct (hide sem) (binding hf reply runs) index (costs hf)
    (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      J₀ (I₀).wire g₀ Efficient) _ _ _ _ ((G₀).sourceClock_polynomial front.toReduction)
    (fun hidden => V19MeasuredBranchSimulator.guarantee _ G₀ hidden
      (V19CoherentProofCore.measured (normalized hf).secure (code hf) (normalized hf).code))

end

end OwfCommit.V19ConstructProofEndpoint
