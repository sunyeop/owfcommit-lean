import V19RankProofCost
import V19HonestProofEndpoint
import V19CheckedArgument

/-! Instantiate honest efficiency and clocks in the NP argument theorem. -/
namespace OwfCommit.V19RankProofEndpoint

open Filter ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction VerifiedSimulation V19SharedOpeningProgram
open V19OpeningProofHardware V19CheckedCommitment
open scoped Matrix.Norms.L2Operator
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19HonestProofTiming (Efficient Charged)
open V19RankProofCost (work polynomial spent selected)
open V19RankProofMachines (query)
open V19StackProofUnary (ones)
open V19RoutineProofSequence (serial)
open V19RankProofTable (tableOf)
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
local notation "wire" => (verifiers).toWire
  (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)
local notation "tree" => V19InputSizedVerifier.compactTree I f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

def arithmetic : V19RankProofMachines.Arithmetic := Classical.choice V19RankProofMachines.build

include hf C W in
def costs : HonestArgumentCost.LocalCosts protocol :=
  (V19HonestProofEndpoint.machine hf C W).costs (work arithmetic) (polynomial arithmetic)

include hf C W in
theorem charged : Charged (V19HonestProofEndpoint.machine hf C W) (costs I f hf C W) :=
  V19HonestProofTiming.charged _ _ _

include hf C W in
theorem sampler (h n : ℕ) (tapes : List (PermutationTapeMachine.Trial h)) (len : tapes.length = n) :
    ∃ first last : V19UniformWordMachine.Result,
      arithmetic.limit.run (ones h).length (ones h) = some first ∧
      first.output = List.ofFn (PermutationTapeMachine.limit h) ∧
      arithmetic.route.run (query h (selected tapes).1).length (query h (selected tapes).1) = some last ∧
      last.output = serial ones (tableOf (PermutationTapeMachine.run h tapes)) ∧
      spent (ones h) first + (selected tapes).2 + spent (query h (selected tapes).1) last ≤
        HonestArgumentCost.roundWork (costs I f hf C W) .prover n h := by
  subst n
  obtain ⟨a,b,first,eq,last,out,le⟩ := V19RankProofCost.account arithmetic h tapes
  refine ⟨a,b,first,eq,last,out,le.trans ?_⟩
  simp only [HonestArgumentCost.roundWork,costs,V19HonestProofTiming.Protocol.costs]
  omega

variable (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) V19UniformSender.interpreter
    (V19SenderReflection.finiteFor I f V19UniformSender.interpreter)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) (V19BoundProofEndpoint.bound (I := I) (f := f))).constant))
  (emitters : Emitters I f)

include hf C W target emitters in
/-- Derive index and hash widths, honest machines, permutation decoding, and all
five local clocks. The opening and adaptive simulation conditions remain explicit. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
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
      (V19NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks front.toReduction (costs I f hf C W)) verifiers
      (V19MeasuredBranchSimulator.rounds protocol (V19PhaseProofEndpoint.generated D))
      (SourceSimulator.registerClock front.toReduction (V19PhaseProofEndpoint.generated D).clock).time :=
  V19CheckedArgument.argumentFromForward I f hf (efficient := Efficient)
    (V19HonestProofEndpoint.efficient hf C W) (V19HonestProofWidth.hash_sizes C).2.1
    target emitters front (V19HonestProofWidth.hash_sizes C).1 (costs I f hf C W) opening D overlap

end

end OwfCommit.V19RankProofEndpoint
