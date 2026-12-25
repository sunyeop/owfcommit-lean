import V19RankProofEndpoint
import V19PadProofNormalize

/-! Use the normalized one-way family in both security statements. The hash, the reduction and the circuit conditions refer to this new family. -/
namespace OwfCommit.V19PadProofEndpoint

open Filter ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19OpeningProofHardware V19CheckedCommitment
open scoped Matrix.Norms.L2Operator
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19HonestProofTiming (Efficient Charged)
open V19PadProofNormalize (Secure normalized)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} (I : Index F)
  (hf : Secure f) (C : Code I)

local notation "normFn" => (normalized hf).g
local notation "sender" => V19UniformSender.interpreter
local notation "protocol" => V19PublicTheorem.protocol I.wire normFn
local notation "verifiers" => V19InputSizedVerifier.compactPrograms I normFn
local notation "wire" => (verifiers).toWire
  (V19TrafficCalendar.codec I.wire normFn) (V19TrafficArgument.incoming I normFn)
local notation "tree" => V19InputSizedVerifier.compactTree I normFn

include hf C in
theorem honest : Efficient protocol ∧ PerfectlyCorrect protocol ∧
    ∀ B : SenderSemantics, StatisticallyHiding B.execution protocol :=
  ⟨V19HonestProofEndpoint.efficient (normalized hf).secure C (normalized hf).code,
    V19PublicTheorem.perfectlyCorrect _ _,fun B => V19PublicHiding.statisticallyHiding B _ _⟩

include hf C in
def costs : HonestArgumentCost.LocalCosts protocol :=
  V19RankProofEndpoint.costs I normFn (normalized hf).secure C (normalized hf).code

include hf C in
theorem charged :
    Charged (V19HonestProofEndpoint.machine (normalized hf).secure C (normalized hf).code)
      (costs I hf C) :=
  V19RankProofEndpoint.charged I normFn (normalized hf).secure C (normalized hf).code

include hf C in
theorem commitment
    (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := normFn)
    (M := V19FairTapeMachine.original V19UniformInverter.backend (normalized hf).width) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I normFn V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := normFn) (V19BoundProofEndpoint.bound (I := I) (f := normFn))).constant))
  (emitters : Emitters I normFn) : Efficient protocol ∧ V19TrafficArgument.Commitment I normFn sender :=
  V19HonestProofEndpoint.commitment (normalized hf).secure C (normalized hf).code target emitters

include hf C in
theorem argument
    (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := normFn)
    (M := V19FairTapeMachine.original V19UniformInverter.backend (normalized hf).width) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I normFn V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := normFn) (V19BoundProofEndpoint.bound (I := I) (f := normFn))).constant))
  (emitters : Emitters I normFn) {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : ∀ (A : V19SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : V19UniformSender.Program, Bounded cap u ∧
        Nonempty (Calls (V19UniformOpeningReduction.binarySource front.toReduction I.wire normFn A m)
          ((sender).circuit protocol u m) protocol m (V19UniformPublicStop.live I.wire normFn protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : V19PhaseProofEndpoint.Forward wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : V19AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (D.program A J).bits),
        ‖1 - V19SimProof.pathOverlap (tree A J) L (D.program A J) fit (D.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    V19TrafficArgument.Conclusion (I := I) (f := normFn) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (costs I hf C)) verifiers
      (V19MeasuredBranchSimulator.rounds protocol (V19PhaseProofEndpoint.generated D))
      (SourceSimulator.registerClock front.toReduction (V19PhaseProofEndpoint.generated D).clock).time :=
  V19RankProofEndpoint.argument I normFn (normalized hf).secure C (normalized hf).code
    target emitters front opening D overlap

end

end OwfCommit.V19PadProofEndpoint
