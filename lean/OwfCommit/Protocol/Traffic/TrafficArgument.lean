import OwfCommit.Protocol.Traffic.CompactCompleteness
import OwfCommit.OneWayness.InverterGateError
import OwfCommit.Protocol.NativeArgument
import OwfCommit.Protocol.Traffic.CompactGraph
import OwfCommit.Protocol.Traffic.CompactVerifier
import OwfCommit.Protocol.Traffic.TrafficCalendar
import OwfCommit.Circuits.Gates.SelectorWidthCode
import OwfCommit.Binding.Reduction.SenderReflection
import OwfCommit.Arguments.Provers.ApproximatePrefix
import OwfCommit.Simulation.Implementation.ApproximateSimulator

/-!
# Commitment security and the NP argument on public transcripts

The public transcript records messages in chronological order. The proof accounts for
approximation errors in opening operations and in simulation against a verifier
entangled with a reference system.
-/
namespace OwfCommit.TrafficArgument
open ClassicalInteraction PublicHashKey NativeSenderOpening NativeCHVCompiler
open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2200

attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

/-- Encode the sender's message for the receiver. A scheduled word can be omitted when the
public history determines it. A deviation is transmitted in full. -/
abbrev incoming (n : ℕ) := CompactReceiver.Incoming.schedule (TrafficCalendar.schedule I.wire f n)

local notation "protocol" => PublicTheorem.protocol I.wire f
local notation "codec" => TrafficCalendar.codec I.wire f
local notation "live" => UniformPublicStop.live I.wire f

/-- The compact encoding records the public exchanges. In slots with no public message, it
still accounts for the sender's private operations and the receiver's random tape. -/
structure Commitment (J : Interpreter) : Prop where
  correct : CompactPrograms.Correct codec protocol
  statisticallyHiding : CompactReceiver.Hiding protocol codec (incoming I f)
  collapseBinding : CompactPrograms.Binding codec protocol (CompactPrograms.compact codec J) (live protocol)

/-- Verifiers that can condition their actions on the public history and produce an optional
reply. -/
abbrev Verifiers := CompactVerifier.Programs (fun _ => PublicTraffic.History) (fun _ => Option Message)

/-- The model of the verifier's view after reducing the statement to a graph and simulating
the scheduled rounds. -/
abbrev views {K R} (D : WitnessPreservingReduction K R) (N : Verifiers)
    (rounds : SZKApproximateRepeats.RoundFamily (N.toWire codec (incoming I f))) :=
  CompiledViews.model D (N.approxSchedule codec (incoming I f) rounds).model

/-- The argument uses a fixed reduction and the public bit protocol. Completeness holds on
honest inputs. Soundness averages over the joint preparation of a false statement and
prover workspace, then over the interaction. Statistical simulation includes the
verifier's reference system. The cost bounds cover the honest parties and the simulator. -/
structure Conclusion {K R} (D : WitnessPreservingReduction K R) (J : Interpreter)
    (U : ProverInstruments.Family R) (efficient : BitProtocol → Prop) (clocks : HonestClocks)
    (N : Verifiers) (rounds : SZKApproximateRepeats.RoundFamily (N.toWire codec (incoming I f)))
    (time : N.Verifier → ℕ → Message → ℕ → ℕ) : Prop where
  commitment : Commitment I f J
  efficientProtocol : efficient protocol
  honestTime : clocks.Polynomial protocol
  compactComplete : CompactCompleteness.Complete codec protocol D
  wireComplete : WireComplete D protocol
  security : ArgumentSecurity D (CompactGraph.falseRuns codec U.machines WireSoundness.verifier)
    (views I f D N rounds) protocol
  compiledViews : SourceSimulator.SecureWith (R := R) (views I f D N rounds) protocol id
  simulatorTime : SourceSimulator.Polynomial id time

variable (B : FairTapeMachine.Backend) (J : Interpreter)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (hf : IsPostQuantumOWF (FairTapeMachine.original B d) f) {efficient : BitProtocol → Prop}
  (estimates : FiniteGateCompiler.Estimates) (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (inCode : FairTapeMachine.WidthCode F.input) (outCode : FairTapeMachine.WidthCode F.output)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := FairTapeMachine.original B d) J (SenderReflection.finiteFor I f J) (2*(CHVIdealBound.calibration (I := I) (f := f) ideal).constant))
  (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    InverterGateError.LocalCompilation I f J (SenderReflection.finiteFor I f J) ideal
      (fun w => FairTapeMachine.original B (fun n => d n+w n)) u sign k a)

include hf honest width inCode outCode estimates hash codes in
private theorem nativeSecurity :
    efficient protocol ∧ PerfectlyCorrect protocol ∧
      StatisticallyHiding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol ∧
      CollapseBinding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol :=
  InverterValidExecution.commitment I f J (SenderReflection.finiteFor I f J) ideal
    (FairTapeMachine.fairInput (B := B) hf.outputLength) width hf estimates honest hash
    (fun u sign k a => (SelectorWidthCode.attach I f inCode outCode width (codes u sign k a)).toCopy.averageCode)

private theorem compactOfNative {efficient : BitProtocol → Prop}
    (correct : PerfectlyCorrect protocol)
    (hide : StatisticallyHiding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol)
    (bind : CollapseBinding (NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol) :
    Commitment I f J :=
  ⟨(CompactPrograms.correct_iff codec protocol).2 correct,
    (CompactReceiver.hiding_iff (NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
      protocol codec (incoming I f)).2 hide,
    (CompactPrograms.binding_compact codec protocol J efficient live).2 bind⟩

include hf honest width inCode outCode estimates hash codes in
/-- Compact commitment security independently of the NP compiler and simulator. -/
theorem commitment : efficient protocol ∧ Commitment I f J := by
  obtain ⟨fast,correct,hide,bind⟩ := nativeSecurity I f B J ideal hf estimates honest width inCode outCode hash codes
  exact ⟨fast,compactOfNative I f J (efficient := efficient) correct hide bind⟩

include hf honest width inCode outCode estimates hash codes in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : NPApproximatePrefix.Compilation front.toReduction U gens lengths J I.wire f)
    (N : Verifiers) {G : SimulatorCost.GateSet}
    (sim : SZKForwardBackend.Canonical (N.toWire codec (incoming I f)) G protocol)
    {H : SimulatorCost.GateSet} (physical : SZKApproximateSimulator.Synthesis (H := H) sim.backend)
    (costs : physical.LocalCost) :
    Conclusion (I := I) (f := f) front.toReduction J (NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction costs.clock).time := by
  let sem := NativePreparedCommitment.semantics (I := I) (f := f) J efficient
  obtain ⟨fast,correct,hide,bind⟩ := nativeSecurity I f B J ideal hf estimates honest width inCode outCode hash codes
  have secure := CompactVerifier.approxSecureWith codec (incoming I f) N (B := sem) front.toReduction
    sim.backend.faithfulDilation physical.rounds hide physical.guarantee
  refine {
    commitment := compactOfNative I f J (efficient := efficient) correct hide bind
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
    simulatorTime := costs.sourceClock_polynomial front.toReduction }
  rw [CompactGraph.falseRuns_eq]
  exact (opening.realization front.toReduction U gens lengths J I.wire f).sound efficient correct bind

end
end OwfCommit.TrafficArgument
