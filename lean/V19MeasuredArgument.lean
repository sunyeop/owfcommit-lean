import V19TrafficArgument
import V19MeasuredSimulator
import V19InterpreterScope
import V19CandidateDilationCertificate
import V19GateOpening

/-! Security for a generated physical simulator. Verifying the measured branch
of the forward circuit suffices even when the native verifier uses another
representation of its discarded measurement records. -/
namespace OwfCommit.V19MeasuredArgument
open ClassicalInteraction V19PublicKey NativeSenderOpening
open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

open private OwfCommit.V19TrafficArgument.nativeSecurity OwfCommit.V19TrafficArgument.compactOfNative
  from V19TrafficArgument

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (J : Interpreter)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  {efficient : BitProtocol → Prop} (estimates : V19FiniteGateCompiler.Estimates)
  (honest : efficient (V19PublicTheorem.protocol I.wire f)) (width : HonestArgumentCost.Polynomial F.input)
  (inCode : V19FairTapeMachine.WidthCode F.input) (outCode : V19FairTapeMachine.WidthCode F.output)
  (hash : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original V19UniformInverter.backend d) J (V19SenderReflection.finiteFor I f J)
    (2*(V19CHVIdealBound.calibration (I := I) (f := f) ideal).constant))
  (inverters : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    V19CandidateDilation.Certificate I f J (V19SenderReflection.finiteFor I f J) ideal u sign k a)

local notation "protocol" => V19PublicTheorem.protocol I.wire f
local notation "codec" => V19TrafficCalendar.codec I.wire f

include hf honest estimates width inCode outCode hash inverters in
theorem commitment : efficient protocol ∧ V19TrafficArgument.Commitment I f J :=
  V19TrafficArgument.commitment I f V19UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)

include hf honest estimates width inCode outCode hash inverters in
/-- A fixed operational adversary is covered by one registered program
across security parameters; its private operations may be re-encoded. -/
theorem operationalBinding (S : Interpreter) (covers : V19InterpreterScope.Covers S J protocol) :
    CollapseBinding (S.semantics efficient (V19UniformPublicStop.live I.wire f)).execution protocol :=
  V19InterpreterScope.binding_of_compact_covers codec S J protocol efficient
    (V19UniformPublicStop.live I.wire f) covers
    (commitment I f J ideal hf estimates honest width inCode outCode hash inverters).2.collapseBinding

include width in
/-- Use the same native commitment guarantee with any certified inversion reduction. -/
theorem argumentFromCommitment {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (image : HonestArgumentCost.Polynomial d) (fast : efficient protocol)
    (correct : PerfectlyCorrect protocol)
    (hide : StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol)
    (bind : CollapseBinding (J.semantics efficient (V19UniformPublicStop.live I.wire f)).execution protocol)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (sound : PerfectlyCorrect protocol →
      CollapseBinding (J.semantics efficient (V19UniformPublicStop.live I.wire f)).execution protocol →
      ∀ A, Negligible (fun n => ((V19NPGenerator.install U gens).machines.falseRuns
        WireSoundness.verifier).experiment front.toReduction protocol A n true))
    (N : V19TrafficArgument.Verifiers)
    (D : (N.toWire codec (V19TrafficArgument.incoming I f)).FaithfulDilation)
    (rounds : V19SZKApproximateRepeats.RoundFamily (N.toWire codec (V19TrafficArgument.incoming I f)))
    (clock : N.Verifier → ℕ → Message → ℕ → ℕ) (runtime : SourceSimulator.Polynomial id clock)
    (simulation : StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol →
      V19SZKApproximateRepeats.Guarantee (N.toWire codec (V19TrafficArgument.incoming I f)) D rounds protocol) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N rounds clock := by
  let sem := V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient
  have secure := V19CompactVerifier.approxSecureWith codec (V19TrafficArgument.incoming I f) N (B := sem)
    front.toReduction D rounds hide (simulation hide)
  refine {
    commitment := OwfCommit.V19TrafficArgument.compactOfNative I f J (efficient := efficient) correct hide bind
    efficientProtocol := fast
    honestTime := (HonestArgumentCost.v19 I.wire f front.toReduction cost width image
      (V19Realization.wirePolynomial index width)).polynomial
    compactComplete := V19CompactCompleteness.v19 front.toReduction I.wire f
    wireComplete := complete_on_wire front.toReduction protocol correct
    security := {
      complete := fun n _ _ hw => front.toReduction.repeated_perfectCompleteness protocol correct n hw
      sound := ?_
      zeroKnowledge := fun A => ⟨A,secure A⟩ }
    compiledViews := secure
    simulatorTime := runtime }
  rw [V19CompactGraph.falseRuns_eq]
  exact sound correct bind

include hf honest estimates width inCode outCode hash inverters in
/-- Assemble the argument with a physical round comparison derived from statistical hiding. -/
theorem argumentOfGuarantee {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (sound : PerfectlyCorrect protocol →
      CollapseBinding (J.semantics efficient (V19UniformPublicStop.live I.wire f)).execution protocol →
      ∀ A, Negligible (fun n => ((V19NPGenerator.install U gens).machines.falseRuns
        WireSoundness.verifier).experiment front.toReduction protocol A n true))
    (N : V19TrafficArgument.Verifiers)
    (D : (N.toWire codec (V19TrafficArgument.incoming I f)).FaithfulDilation)
    (rounds : V19SZKApproximateRepeats.RoundFamily (N.toWire codec (V19TrafficArgument.incoming I f)))
    (clock : N.Verifier → ℕ → Message → ℕ → ℕ) (runtime : SourceSimulator.Polynomial id clock)
    (simulation : StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol →
      V19SZKApproximateRepeats.Guarantee (N.toWire codec (V19TrafficArgument.incoming I f)) D rounds protocol) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N rounds clock := by
  obtain ⟨fast,correct,hide,bind⟩ := OwfCommit.V19TrafficArgument.nativeSecurity
    I f V19UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)
  exact argumentFromCommitment I f J width front hf.outputLength fast correct hide bind index cost
    U gens sound N D rounds clock runtime simulation

include hf honest estimates width inCode outCode hash inverters in
/-- Assemble the argument after proving native soundness from commitment binding. -/
theorem argumentOfBinding {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (sound : PerfectlyCorrect protocol →
      CollapseBinding (J.semantics efficient (V19UniformPublicStop.live I.wire f)).execution protocol →
      ∀ A, Negligible (fun n => ((V19NPGenerator.install U gens).machines.falseRuns
        WireSoundness.verifier).experiment front.toReduction protocol A n true))
    (N : V19TrafficArgument.Verifiers)
    (physical : V19MeasuredSimulator.Registration (N.toWire codec (V19TrafficArgument.incoming I f)) protocol) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  argumentOfGuarantee I f J ideal hf estimates honest width inCode outCode hash inverters front index cost
    U gens sound N physical.dilation physical.rounds _ (physical.sourceClock_polynomial front.toReduction)
    (fun _ => physical.guarantee)

include hf honest estimates width inCode outCode hash inverters in
/-- The physical verifier supplies its own workspace and its initialized action. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    {openingGates : SimulatorCost.GateSet}
    (opening : V19GateOpening.FixedCompilation front.toReduction U gens lengths J I.wire f openingGates)
    (N : V19TrafficArgument.Verifiers)
    (physical : V19MeasuredSimulator.Registration (N.toWire codec (V19TrafficArgument.incoming I f)) protocol) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time :=
  argumentOfBinding I f J ideal hf estimates honest width inCode outCode hash inverters front index cost U gens
    ((opening.realization front.toReduction U gens lengths J I.wire f openingGates
      V19FiniteGateSet.gates).sound efficient) N physical

end
end OwfCommit.V19MeasuredArgument
