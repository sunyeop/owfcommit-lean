import V19RankProofEndpoint
import V19RejectProofLink

/-! It suffices to realize the successful branch on admissible private registers.
    Refused rounds and both phase lists are generated here. -/
namespace OwfCommit.V19RejectProofEndpoint

open Filter ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19OpeningProofHardware V19CheckedCommitment
open scoped Matrix.Norms.L2Operator
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19HonestProofTiming (Efficient Charged)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound
  V19InverterTapeTheorem.family V19InputSizedVerifier.compactTree

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "sender" => V19UniformSender.interpreter
local notation "protocol" => V19PublicTheorem.protocol I.wire f
local notation "verifiers" => V19InputSizedVerifier.compactPrograms I f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

variable (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) (V19BoundProofEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf C W target emitters in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (opening : ∀ (A : V19SharedOpeningProgram.Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : V19UniformSender.Program, Bounded cap u ∧
        Nonempty (Calls (V19UniformOpeningReduction.binarySource front.toReduction I.wire f A m)
          ((sender).circuit protocol u m) protocol m (V19UniformPublicStop.live I.wire f protocol m)
          (inversePower m loss) (inversePower m (loss+t+1))))
    (D : V19RejectProofLink.Source)
    (ok : ∀ A, V19RejectProofColumns.Correct protocol (D A)) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (V19RankProofEndpoint.costs I f hf C W)) verifiers
      (V19MeasuredBranchSimulator.rounds protocol (V19RejectProofLink.generated I f D))
      (SourceSimulator.registerClock front.toReduction (V19RejectProofLink.generated I f D).clock).time := by
  let G := V19RejectProofLink.generated I f D
  have width := (V19HonestProofWidth.hash_sizes C).2.1
  obtain ⟨fast,correct,hide,bind⟩ :=
    V19CheckedCommitment.native I f hf (efficient := Efficient)
      (V19HonestProofEndpoint.efficient hf C W) width target emitters
  have transfer := binary_transfer front.toReduction I.wire f opening
  have accuracy := V19RejectProofLink.measured I f D ok
  exact V19MeasuredArgument.argumentFromCommitment I f sender width front hf.outputLength
    fast correct hide bind (V19HonestProofWidth.hash_sizes C).1
    (V19RankProofEndpoint.costs I f hf C W) (uniformFamily R) uniformGenerators
    (transfer.sound front.toReduction (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      sender I.wire f Efficient) _ _ _ _ (G.sourceClock_polynomial front.toReduction)
    (fun hidden => V19MeasuredBranchSimulator.guarantee _ G hidden accuracy)

end

end OwfCommit.V19RejectProofEndpoint
