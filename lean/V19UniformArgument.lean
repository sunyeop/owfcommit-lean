import V19TrafficArgument
import V19CanonicalSimulator
import V19InverterWordCertificate
import V19GateOpening

/-! The v19 theorem in the registered finite-machine model. The OWF inverter
and the simulator consume actual bit programs; their quantum words use the
same fixed alphabet. The reduction still requires the native CHV/hash
correspondences, the specified honest costs and the compiler certificates. -/
namespace OwfCommit.V19UniformArgument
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
    V19InverterWordCertificate.Certificate I f J (V19SenderReflection.finiteFor I f J) ideal u sign k a)

local notation "protocol" => V19PublicTheorem.protocol I.wire f
local notation "codec" => V19TrafficCalendar.codec I.wire f

include hf honest estimates width inCode outCode hash inverters in
theorem commitment : efficient protocol ∧ V19TrafficArgument.Commitment I f J :=
  V19TrafficArgument.commitment I f V19UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)

include hf honest estimates width inCode outCode hash inverters in
/-- An optional circuit can prepare an application-specific register layout. -/
theorem argumentWithLayout {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    {openingGates : SimulatorCost.GateSet}
    (opening : V19GateOpening.FixedCompilation front.toReduction U gens lengths J I.wire f openingGates)
    (N : V19TrafficArgument.Verifiers) {G : SimulatorCost.GateSet}
    (sim : V19SZKForwardBackend.Canonical (N.toWire codec (V19TrafficArgument.incoming I f)) G protocol)
    (physical : V19GeneratedSimulator.Implementation sim.backend) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time := by
  let sem := V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient
  obtain ⟨fast,correct,hide,bind⟩ := OwfCommit.V19TrafficArgument.nativeSecurity
    I f V19UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)
  have secure := V19CompactVerifier.approxSecureWith codec (V19TrafficArgument.incoming I f) N (B := sem)
    front.toReduction sim.backend.faithfulDilation physical.rounds hide physical.guarantee
  refine {
    commitment := OwfCommit.V19TrafficArgument.compactOfNative I f J (efficient := efficient) correct hide bind
    efficientProtocol := fast
    honestTime := (HonestArgumentCost.v19 I.wire f front.toReduction cost width hf.outputLength
      (V19Realization.wirePolynomial index width)).polynomial
    compactComplete := V19CompactCompleteness.v19 front.toReduction I.wire f
    wireComplete := complete_on_wire front.toReduction protocol correct
    security := {
      complete := fun n _ _ hw => front.toReduction.repeated_perfectCompleteness protocol correct n hw
      sound := ?_
      zeroKnowledge := fun A => ⟨A,secure A⟩ }
    compiledViews := secure
    simulatorTime := physical.sourceClock_polynomial front.toReduction }
  rw [V19CompactGraph.falseRuns_eq]
  exact (opening.realization front.toReduction U gens lengths J I.wire f openingGates
    V19FiniteGateSet.gates).sound efficient correct bind

include hf honest estimates width inCode outCode hash inverters in
/-- In the manuscript's binary workspace the two phase conditions follow from the wire addresses. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    {openingGates : SimulatorCost.GateSet}
    (opening : V19GateOpening.FixedCompilation front.toReduction U gens lengths J I.wire f openingGates)
    (N : V19TrafficArgument.Verifiers) {G : SimulatorCost.GateSet}
    (sim : V19SZKForwardBackend.Canonical (N.toWire codec (V19TrafficArgument.incoming I f)) G protocol)
    (registered : V19CanonicalSimulator.Registration sim) :
    V19TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N registered.implementation.rounds
      (SourceSimulator.registerClock front.toReduction registered.implementation.clock).time :=
  argumentWithLayout I f J ideal hf estimates honest width inCode outCode hash inverters front index cost
    U gens lengths opening N sim registered.implementation

end
end OwfCommit.V19UniformArgument
