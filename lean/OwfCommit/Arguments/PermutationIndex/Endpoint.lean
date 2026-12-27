import OwfCommit.Arguments.PermutationIndex.Cost
import OwfCommit.Protocol.HonestImplementation.Endpoint
import OwfCommit.Protocol.CheckedArgument

/-! Instantiate honest efficiency and clocks in the NP argument theorem. -/
namespace OwfCommit.PermutationIndexEndpoint

open Filter ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open OpeningFramingHardware CheckedCommitment
open scoped Matrix.Norms.L2Operator
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HonestImplementationTiming (Efficient Charged)
open PermutationIndexCost (work polynomial spent selected)
open PermutationIndexMachines (query)
open StackProgramUnary (ones)
open WordAlgorithmSequence (serial)
open PermutationIndexTable (tableOf)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "sender" => SenderMachine.interpreter
local notation "protocol" => PublicTheorem.protocol I.wire f
local notation "verifiers" => InputSizedVerifier.compactPrograms I f
local notation "wire" => (verifiers).toWire
  (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
local notation "tree" => InputSizedVerifier.compactTree I f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

def arithmetic : PermutationIndexMachines.Arithmetic := Classical.choice PermutationIndexMachines.build

include hf C W in
def costs : HonestArgumentCost.LocalCosts protocol :=
  (HonestImplementationEndpoint.machine hf C W).costs (work arithmetic) (polynomial arithmetic)

include hf C W in
theorem charged : Charged (HonestImplementationEndpoint.machine hf C W) (costs I f hf C W) :=
  HonestImplementationTiming.charged _ _ _

include hf C W in
theorem sampler (h n : ℕ) (tapes : List (PermutationTapeMachine.Trial h)) (len : tapes.length = n) :
    ∃ first last : UniformWordMachine.Result,
      arithmetic.limit.run (ones h).length (ones h) = some first ∧
      first.output = List.ofFn (PermutationTapeMachine.limit h) ∧
      arithmetic.route.run (query h (selected tapes).1).length (query h (selected tapes).1) = some last ∧
      last.output = serial ones (tableOf (PermutationTapeMachine.run h tapes)) ∧
      spent (ones h) first + (selected tapes).2 + spent (query h (selected tapes).1) last ≤
        HonestArgumentCost.roundWork (costs I f hf C W) .prover n h := by
  subst n
  obtain ⟨a,b,first,eq,last,out,le⟩ := PermutationIndexCost.account arithmetic h tapes
  refine ⟨a,b,first,eq,last,out,le.trans ?_⟩
  simp only [HonestArgumentCost.roundWork,costs,HonestImplementationTiming.Protocol.costs]
  omega

variable (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) SenderMachine.interpreter
    (SenderReflection.finiteFor I f SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := f) (ExtractionBoundEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf C W target emitters in
/-- Derive index and hash widths, honest machines, permutation decoding, and all
five local clocks. The opening and adaptive simulation conditions remain explicit. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : ∀ (A : SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧
        Nonempty (Calls (UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : RewindCompilerEndpoint.Forward wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (D.program A J).bits),
        ‖1 - LocalSimulation.pathOverlap (tree A J) L (D.program A J) fit (D.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (costs I f hf C W)) verifiers
      (MeasuredBranchSimulator.rounds protocol (RewindCompilerEndpoint.generated D))
      (SourceSimulator.registerClock front.toReduction (RewindCompilerEndpoint.generated D).clock).time :=
  CheckedArgument.argumentFromForward I f hf (efficient := Efficient)
    (HonestImplementationEndpoint.efficient hf C W) (HonestImplementationWidth.hash_sizes C).2.1
    target emitters front (HonestImplementationWidth.hash_sizes C).1 (costs I f hf C W) opening D overlap

end

end OwfCommit.PermutationIndexEndpoint
