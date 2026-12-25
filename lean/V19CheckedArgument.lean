import V19CheckedCommitment
import V19OpeningProofHardware
import V19SimProofCalls
import V19MeasuredArgument
import V19MatchedColumnSimulator
import V19PhaseProofEndpoint

/-! Derive the time-bounded security statement using the native CHV bound
and finite hardware checks. This theorem is conditional on those checks. -/
namespace OwfCommit.V19CheckedArgument

open Filter ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19OpeningProofHardware V19CheckedCommitment
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "sender" => V19UniformSender.interpreter
local notation "protocol" => V19PublicTheorem.protocol I.wire f
local notation "verifiers" => V19InputSizedVerifier.compactPrograms I f
local notation "wire" => (verifiers).toWire
  (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)
local notation "tree" => V19InputSizedVerifier.compactTree I f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop}
  (honest : efficient (V19PublicTheorem.protocol I.wire f)) (width : HonestArgumentCost.Polynomial F.input)
  (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) (V19BoundProofEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf honest width target emitters in
/-- The global opening transfer and negligible simulator error witnesses
are constructed here. Only initialized columns enter the overlap test. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (opening : ∀ (A : V19SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : V19UniformSender.Program, Bounded cap u ∧
        Nonempty (Calls (V19UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (V19UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (G : V19MeasuredSimulator.Generated wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : V19AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (G.program A J).bits),
        ‖1 - V19SimProof.pathOverlap (tree A J) L (G.program A J) fit (G.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) verifiers
      (V19MeasuredBranchSimulator.rounds protocol G) (SourceSimulator.registerClock front.toReduction G.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ :=
    V19CheckedCommitment.native I f hf honest width target emitters
  have transfer := binary_transfer front.toReduction I.wire f opening
  have calls := V19SimProof.byCalls_of_overlap I f G overlap
  have accuracy := V19MatchedColumnSimulator.measured_of_columns _ G
    (V19InputSizedVerifier.compact_accuracy I f G calls)
  exact V19MeasuredArgument.argumentFromCommitment I f sender width front hf.outputLength
    fast correct hide bind index cost (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      sender I.wire f efficient) _ _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hidden => V19MeasuredBranchSimulator.guarantee _ G hidden accuracy)

include hf honest width target emitters in
/-- Generate both exact phase lists and the full bounded compiler internally. -/
theorem argumentFromForward {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (opening : ∀ (A : V19SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : V19UniformSender.Program, Bounded cap u ∧
        Nonempty (Calls (V19UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (V19UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : V19PhaseProofEndpoint.Forward wire)
    (overlap : ∀ (A : (wire).Verifier) (J : GuessCircuitCost.Round),
      ∃ (L : V19AdaptivePathDilation.Layout (tree A J)) (fit : L.bits + 1 = (D.program A J).bits),
        ‖1 - V19SimProof.pathOverlap (tree A J) L (D.program A J) fit (D.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) efficient
      (HonestArgumentCost.clocks front.toReduction cost) verifiers
      (V19MeasuredBranchSimulator.rounds protocol (V19PhaseProofEndpoint.generated D))
      (SourceSimulator.registerClock front.toReduction (V19PhaseProofEndpoint.generated D).clock).time :=
  argument I f hf honest width target emitters front index cost opening
    (V19PhaseProofEndpoint.generated D) overlap

end
end OwfCommit.V19CheckedArgument
