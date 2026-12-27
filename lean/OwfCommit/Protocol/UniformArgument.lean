import OwfCommit.Protocol.Traffic.TrafficArgument
import OwfCommit.Simulation.CanonicalSimulator
import OwfCommit.OneWayness.InverterWordCertificate
import OwfCommit.Protocol.Traffic.GateOpening

/-!
# The commitment and NP argument in the finite-machine model

The inverter and simulator use classical bit programs and the same finite quantum gate
set. This theorem takes the CHV and hash comparisons, costs for the honest parties and
compiler certificates as hypotheses.
-/
namespace OwfCommit.UniformArgument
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
    InverterWordCertificate.Certificate I f J (SenderReflection.finiteFor I f J) ideal u sign k a)

local notation "protocol" => PublicTheorem.protocol I.wire f
local notation "codec" => TrafficCalendar.codec I.wire f

include hf honest estimates width inCode outCode hash inverters in
/-- Use each certified inverter program in the binding reduction and transfer the resulting
commitment guarantees to the compact transcript. -/
theorem commitment : efficient protocol ∧ TrafficArgument.Commitment I f J :=
  TrafficArgument.commitment I f UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)

include hf honest estimates width inCode outCode hash inverters in
/-- Combine the binary graph compiler, the physical opening reduction and the simulator
implementation, allowing a separate circuit for register layout. -/
theorem argumentWithLayout {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    {openingGates : SimulatorCost.GateSet}
    (opening : GateOpening.FixedCompilation front.toReduction U gens lengths J I.wire f openingGates)
    (N : TrafficArgument.Verifiers) {G : SimulatorCost.GateSet}
    (sim : SZKForwardBackend.Canonical (N.toWire codec (TrafficArgument.incoming I f)) G protocol)
    (physical : GeneratedSimulator.Implementation sim.backend) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction physical.clock).time := by
  let sem := NativePreparedCommitment.semantics (I := I) (f := f) J efficient
  obtain ⟨fast,correct,hide,bind⟩ := OwfCommit.TrafficArgument.nativeSecurity
    I f UniformInverter.backend J ideal hf estimates honest width inCode outCode hash
    (fun u sign k a => (inverters u sign k a).toRaw)
  have secure := CompactVerifier.approxSecureWith codec (TrafficArgument.incoming I f) N (B := sem)
    front.toReduction sim.backend.faithfulDilation physical.rounds hide physical.guarantee
  refine {
    commitment := OwfCommit.TrafficArgument.compactOfNative I f J (efficient := efficient) correct hide bind
    efficientProtocol := fast
    honestTime := (HonestArgumentCost.protocolAccounting I.wire f front.toReduction cost width hf.outputLength
      (ArgumentRealization.wirePolynomial index width)).polynomial
    compactComplete := CompactCompleteness.protocol_complete front.toReduction I.wire f
    wireComplete := complete_on_wire front.toReduction protocol correct
    security := {
      complete := fun n _ _ hw => front.toReduction.repeated_perfectCompleteness protocol correct n hw
      sound := ?_
      zeroKnowledge := fun A => ⟨A,secure A⟩ }
    compiledViews := secure
    simulatorTime := physical.sourceClock_polynomial front.toReduction }
  rw [CompactGraph.falseRuns_eq]
  exact (opening.realization front.toReduction U gens lengths J I.wire f openingGates
    FiniteGateSet.gates).sound efficient correct bind

include hf honest estimates width inCode outCode hash inverters in
/-- For the canonical binary layout, the checked wire addresses certify the two phase
operations of the simulator. -/
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    {openingGates : SimulatorCost.GateSet}
    (opening : GateOpening.FixedCompilation front.toReduction U gens lengths J I.wire f openingGates)
    (N : TrafficArgument.Verifiers) {G : SimulatorCost.GateSet}
    (sim : SZKForwardBackend.Canonical (N.toWire codec (TrafficArgument.incoming I f)) G protocol)
    (registered : CanonicalSimulator.Registration sim) :
    TrafficArgument.Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N registered.implementation.rounds
      (SourceSimulator.registerClock front.toReduction registered.implementation.clock).time :=
  argumentWithLayout I f J ideal hf estimates honest width inCode outCode hash inverters front index cost
    U gens lengths opening N sim registered.implementation

end
end OwfCommit.UniformArgument
