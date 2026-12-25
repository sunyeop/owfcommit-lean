import V19CoherentProofEndpoint
import V19PadProofEndpoint

/-! The normalized OWF already supplies its output width. Both the simulator and the execution clock are explicit. -/
namespace OwfCommit.V19CoherentProofNormalized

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
local notation "gen" => V19RejectProofLink.generated I normFn
  (V19CoherentProofCore.source (normalized hf).secure C (normalized hf).code)

theorem simulator {R} (front : DirectedHamiltonian.BinaryCompiler R) :
    SourceSimulator.SecureWith (R := R)
      (V19TrafficArgument.views I normFn front.toReduction verifiers
        (V19MeasuredBranchSimulator.rounds protocol gen)) protocol id ∧
    SourceSimulator.Polynomial id (SourceSimulator.registerClock front.toReduction (gen).clock).time :=
  V19CoherentProofEndpoint.simulator I normFn (normalized hf).secure C (normalized hf).code front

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
          (inversePower m loss) (inversePower m (loss+t+1)))) :
    V19TrafficArgument.Conclusion (I := I) (f := normFn) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (V19PadProofEndpoint.costs I hf C)) verifiers
      (V19MeasuredBranchSimulator.rounds protocol (gen))
      (SourceSimulator.registerClock front.toReduction (gen).clock).time :=
  V19CoherentProofEndpoint.argument I normFn (normalized hf).secure C (normalized hf).code
    target emitters front opening

end

end OwfCommit.V19CoherentProofNormalized
