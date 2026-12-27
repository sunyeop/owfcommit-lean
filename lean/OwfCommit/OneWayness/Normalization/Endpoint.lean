import OwfCommit.Arguments.PermutationIndex.Endpoint
import OwfCommit.OneWayness.Normalization.Normalize

/-! Use the normalized one-way family in both security statements. The hash, the reduction and the circuit conditions refer to this new family. -/
namespace OwfCommit.NormalizationEndpoint

open Filter ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation SharedOpeningProgram
open OpeningFramingHardware CheckedCommitment
open scoped Matrix.Norms.L2Operator
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HonestImplementationTiming (Efficient Charged)
open LengthNormalization (Secure normalized)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} (I : Index F)
  (hf : Secure f) (C : Code I)

local notation "normFn" => (normalized hf).g
local notation "sender" => SenderMachine.interpreter
local notation "protocol" => PublicTheorem.protocol I.wire normFn
local notation "verifiers" => InputSizedVerifier.compactPrograms I normFn
local notation "wire" => (verifiers).toWire
  (TrafficCalendar.codec I.wire normFn) (TrafficArgument.incoming I normFn)
local notation "tree" => InputSizedVerifier.compactTree I normFn

include hf C in
theorem honest : Efficient protocol ∧ PerfectlyCorrect protocol ∧
    ∀ B : SenderSemantics, StatisticallyHiding B.execution protocol :=
  ⟨HonestImplementationEndpoint.efficient (normalized hf).secure C (normalized hf).code,
    PublicTheorem.perfectlyCorrect _ _,fun B => PublicHiding.statisticallyHiding B _ _⟩

include hf C in
def costs : HonestArgumentCost.LocalCosts protocol :=
  PermutationIndexEndpoint.costs I normFn (normalized hf).secure C (normalized hf).code

include hf C in
theorem charged :
    Charged (HonestImplementationEndpoint.machine (normalized hf).secure C (normalized hf).code)
      (costs I hf C) :=
  PermutationIndexEndpoint.charged I normFn (normalized hf).secure C (normalized hf).code

include hf C in
theorem commitment
    (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := normFn)
    (M := FairTapeMachine.original UniformInverter.backend (normalized hf).width) SenderMachine.interpreter
    (SenderReflection.finiteFor I normFn SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := normFn) (ExtractionBoundEndpoint.bound (I := I) (f := normFn))).constant))
  (emitters : Emitters I normFn) : Efficient protocol ∧ TrafficArgument.Commitment I normFn sender :=
  HonestImplementationEndpoint.commitment (normalized hf).secure C (normalized hf).code target emitters

include hf C in
theorem argument
    (target : NativePreparedCommitment.InterpreterTarget (I := I) (f := normFn)
    (M := FairTapeMachine.original UniformInverter.backend (normalized hf).width) SenderMachine.interpreter
    (SenderReflection.finiteFor I normFn SenderMachine.interpreter)
    (2*(CHVIdealBound.calibration (I := I) (f := normFn) (ExtractionBoundEndpoint.bound (I := I) (f := normFn))).constant))
  (emitters : Emitters I normFn) {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : ∀ (A : SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧
        Nonempty (Calls (UniformOpeningReduction.binarySource front.toReduction I.wire normFn A m)
          ((sender).circuit protocol u m) protocol m (UniformPublicStop.live I.wire normFn protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : RewindCompilerEndpoint.Forward wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (D.program A J).bits),
        ‖1 - LocalSimulation.pathOverlap (tree A J) L (D.program A J) fit (D.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    TrafficArgument.Conclusion (I := I) (f := normFn) front.toReduction sender
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (costs I hf C)) verifiers
      (MeasuredBranchSimulator.rounds protocol (RewindCompilerEndpoint.generated D))
      (SourceSimulator.registerClock front.toReduction (RewindCompilerEndpoint.generated D).clock).time :=
  PermutationIndexEndpoint.argument I normFn (normalized hf).secure C (normalized hf).code
    target emitters front opening D overlap

end

end OwfCommit.NormalizationEndpoint
