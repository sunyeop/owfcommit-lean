import V19CoherentProofCore
import V19RejectProofEndpoint

/-! A finite simulator compiled from the public protocols and verifier programs. Only commitment security and the opening reduction remain as additional premises. -/
namespace OwfCommit.V19CoherentProofEndpoint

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

local notation "codec" => V19TrafficCalendar.codec I.wire f
local notation "G" => V19RejectProofLink.generated I f (V19CoherentProofCore.source hf C W)
local notation "sim" => V19MeasuredBranchSimulator.rounds protocol G

/-- Simulation uses only the public hash evaluator. In particular its proof is
independent of collision security, of the CHV approximation, and of soundness. -/
theorem simulator {R} (front : DirectedHamiltonian.BinaryCompiler R) :
    SourceSimulator.SecureWith (R := R)
      (V19TrafficArgument.views I f front.toReduction verifiers sim) protocol id ∧
    SourceSimulator.Polynomial id (SourceSimulator.registerClock front.toReduction (G).clock).time := by
  let sem := V19NativePreparedCommitment.semantics (I := I) (f := f) sender Efficient
  have hide := V19PublicHiding.statisticallyHiding sem I.wire f
  have law := V19MeasuredBranchSimulator.guarantee protocol G hide
    (V19CoherentProofCore.measured hf C W)
  exact ⟨V19CompactVerifier.approxSecureWith codec (V19TrafficArgument.incoming I f) verifiers
    (B := sem) front.toReduction _ sim hide law,(G).sourceClock_polynomial front.toReduction⟩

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
          (inversePower m loss) (inversePower m (loss+t+1)))) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction sender
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (V19RankProofEndpoint.costs I f hf C W)) verifiers
      (V19MeasuredBranchSimulator.rounds protocol (V19RejectProofLink.generated I f (V19CoherentProofCore.source hf C W)))
      (SourceSimulator.registerClock front.toReduction (V19RejectProofLink.generated I f (V19CoherentProofCore.source hf C W)).clock).time :=
  V19RejectProofEndpoint.argument I f hf C W target emitters front opening _
    (V19CoherentProofCore.correct hf C W)

end

end OwfCommit.V19CoherentProofEndpoint
