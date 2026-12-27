import OwfCommit.Protocol.Traffic.TrafficArgument
import OwfCommit.Simulation.MeasuredSimulator
import OwfCommit.Model.InterpreterScope
import OwfCommit.Recording.Estimates.CandidateDilationCertificate
import OwfCommit.Protocol.Traffic.GateOpening

/-! Security for a generated physical simulator. Verifying the measured branch
of the forward circuit suffices even when the native verifier uses another
representation of its discarded measurement records. -/
namespace OwfCommit.MeasuredArgument
open ClassicalInteraction PublicHashKey NativeSenderOpening
open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

open private OwfCommit.TrafficArgument.nativeSecurity OwfCommit.TrafficArgument.compactOfNative
  from OwfCommit.Protocol.Traffic.TrafficArgument

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (J : Interpreter)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop} (estimates : FiniteGateCompiler.Estimates)
  (honest : efficient (PublicTheorem.protocol I.wire f)) (width : HonestArgumentCost.Polynomial F.input)
  (inCode : FairTapeMachine.WidthCode F.input) (outCode : FairTapeMachine.WidthCode F.output)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original UniformInverter.backend d) J (SenderReflection.finiteFor I f J)
    (2*(CHVIdealBound.calibration (I := I) (f := f) ideal).constant))
  (inverters : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    CandidateDilation.Certificate I f J (SenderReflection.finiteFor I f J) ideal u sign k a)

local notation "protocol" => PublicTheorem.protocol I.wire f
local notation "codec" => TrafficCalendar.codec I.wire f

include hf honest estimates width inCode outCode hash inverters in
theorem commitment : efficient protocol ∧ TrafficArgument.Commitment I f J :=
  TrafficArgument.commitment I f UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)

include hf honest estimates width inCode outCode hash inverters in
/-- A fixed operational adversary is covered by one registered program
across security parameters; its private operations may be re-encoded. -/
theorem operationalBinding (S : Interpreter) (covers : InterpreterScope.Covers S J protocol) :
    CollapseBinding (S.semantics efficient (UniformPublicStop.live I.wire f)).execution protocol :=
  InterpreterScope.binding_of_compact_covers codec S J protocol efficient
    (UniformPublicStop.live I.wire f) covers
    (commitment I f J ideal hf estimates honest width inCode outCode hash inverters).2.collapseBinding

include width in
/-- Use the same native commitment guarantee with any certified inversion reduction. -/
theorem argumentFromCommitment {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (image : HonestArgumentCost.Polynomial d) (fast : efficient protocol)
    (correct : PerfectlyCorrect protocol)
    (hide : StatisticallyHiding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol)
    (bind : CollapseBinding (J.semantics efficient (UniformPublicStop.live I.wire f)).execution protocol)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (sound : PerfectlyCorrect protocol →
      CollapseBinding (J.semantics efficient (UniformPublicStop.live I.wire f)).execution protocol →
      ∀ A, Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
        WireSoundness.verifier).experiment front.toReduction protocol A n true))
    (N : TrafficArgument.Verifiers)
    (D : (N.toWire codec (TrafficArgument.incoming I f)).FaithfulDilation)
    (rounds : SZKApproximateRepeats.RoundFamily (N.toWire codec (TrafficArgument.incoming I f)))
    (clock : N.Verifier → ℕ → Message → ℕ → ℕ) (runtime : SourceSimulator.Polynomial id clock)
    (simulation : StatisticallyHiding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol →
      SZKApproximateRepeats.Guarantee (N.toWire codec (TrafficArgument.incoming I f)) D rounds protocol) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N rounds clock := by
  let sem := NativePreparedCommitment.semantics (I := I) (f := f) J efficient
  have secure := CompactVerifier.approxSecureWith codec (TrafficArgument.incoming I f) N (B := sem)
    front.toReduction D rounds hide (simulation hide)
  refine {
    commitment := OwfCommit.TrafficArgument.compactOfNative I f J (efficient := efficient) correct hide bind
    efficientProtocol := fast
    honestTime := (HonestArgumentCost.protocolAccounting I.wire f front.toReduction cost width image
      (ArgumentRealization.wirePolynomial index width)).polynomial
    compactComplete := CompactCompleteness.protocol_complete front.toReduction I.wire f
    wireComplete := complete_on_wire front.toReduction protocol correct
    security := {
      complete := fun n _ _ hw => front.toReduction.repeated_perfectCompleteness protocol correct n hw
      sound := ?_
      zeroKnowledge := fun A => ⟨A,secure A⟩ }
    compiledViews := secure
    simulatorTime := runtime }
  rw [CompactGraph.falseRuns_eq]
  exact sound correct bind

include hf honest estimates width inCode outCode hash inverters in
/-- Assemble the argument with a physical round comparison derived from statistical hiding. -/
theorem argumentOfGuarantee {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (sound : PerfectlyCorrect protocol →
      CollapseBinding (J.semantics efficient (UniformPublicStop.live I.wire f)).execution protocol →
      ∀ A, Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
        WireSoundness.verifier).experiment front.toReduction protocol A n true))
    (N : TrafficArgument.Verifiers)
    (D : (N.toWire codec (TrafficArgument.incoming I f)).FaithfulDilation)
    (rounds : SZKApproximateRepeats.RoundFamily (N.toWire codec (TrafficArgument.incoming I f)))
    (clock : N.Verifier → ℕ → Message → ℕ → ℕ) (runtime : SourceSimulator.Polynomial id clock)
    (simulation : StatisticallyHiding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol →
      SZKApproximateRepeats.Guarantee (N.toWire codec (TrafficArgument.incoming I f)) D rounds protocol) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N rounds clock := by
  obtain ⟨fast,correct,hide,bind⟩ := OwfCommit.TrafficArgument.nativeSecurity
    I f UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)
  exact argumentFromCommitment I f J width front hf.outputLength fast correct hide bind index cost
    U gens sound N D rounds clock runtime simulation

include hf honest estimates width inCode outCode hash inverters in
/-- Assemble the argument after proving native soundness from commitment binding. -/
theorem argumentOfBinding {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (sound : PerfectlyCorrect protocol →
      CollapseBinding (J.semantics efficient (UniformPublicStop.live I.wire f)).execution protocol →
      ∀ A, Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
        WireSoundness.verifier).experiment front.toReduction protocol A n true))
    (N : TrafficArgument.Verifiers)
    (physical : MeasuredSimulator.Registration (N.toWire codec (TrafficArgument.incoming I f)) protocol) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  argumentOfGuarantee I f J ideal hf estimates honest width inCode outCode hash inverters front index cost
    U gens sound N physical.dilation physical.rounds _ (physical.sourceClock_polynomial front.toReduction)
    (fun _ => physical.guarantee)

include hf honest estimates width inCode outCode hash inverters in
/-- The physical verifier supplies its own workspace and its initialized action. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    {openingGates : SimulatorCost.GateSet}
    (opening : GateOpening.FixedCompilation front.toReduction U gens lengths J I.wire f openingGates)
    (N : TrafficArgument.Verifiers)
    (physical : MeasuredSimulator.Registration (N.toWire codec (TrafficArgument.incoming I f)) protocol) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  argumentOfBinding I f J ideal hf estimates honest width inCode outCode hash inverters front index cost U gens
    ((opening.realization front.toReduction U gens lengths J I.wire f openingGates
      FiniteGateSet.gates).sound efficient) N physical

end
end OwfCommit.MeasuredArgument
