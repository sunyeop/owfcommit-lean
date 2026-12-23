import V19CompactCompleteness
import V19InverterGateError
import V19NativeArgument
import V19CompactGraph
import V19CompactVerifier
import V19TrafficCalendar
import V19SelectorWidthCode
import V19SenderReflection
import V19NPApproximatePrefix
import V19SZKApproximateSimulator

/-! Commitment security for the chronological public messages of v19, and
the associated NP argument using approximate opening operations and an
approximate simulator for malicious verifiers with a reference system. -/
namespace OwfCommit.V19TrafficArgument
open ClassicalInteraction V19PublicKey NativeSenderOpening V19NativeCHVCompiler
open ArgumentReduction ArgumentTheorem OperationalArgument RelationExecution VerifiedSimulation
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2200

attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

abbrev incoming (n : ℕ) := V19CompactReceiver.Incoming.schedule (V19TrafficCalendar.schedule I.wire f n)

local notation "protocol" => V19PublicTheorem.protocol I.wire f
local notation "codec" => V19TrafficCalendar.codec I.wire f
local notation "live" => V19UniformPublicStop.live I.wire f

/-- The compact security games use the original receivers' coins and the
sender's private operations, even in slots with no public message. -/
structure Commitment (J : Interpreter) : Prop where
  correct : V19CompactPrograms.Correct codec protocol
  statisticallyHiding : V19CompactReceiver.Hiding protocol codec (incoming I f)
  collapseBinding : V19CompactPrograms.Binding codec protocol (V19CompactPrograms.compact codec J) (live protocol)

abbrev Verifiers := V19CompactVerifier.Programs (fun _ => V19PublicTraffic.History) (fun _ => Option Message)

abbrev views {K R} (D : WitnessPreservingReduction K R) (N : Verifiers)
    (rounds : V19SZKApproximateRepeats.RoundFamily (N.toWire codec (incoming I f))) :=
  CompiledViews.model D (N.approxSchedule codec (incoming I f) rounds).model

structure Conclusion {K R} (D : WitnessPreservingReduction K R) (J : Interpreter)
    (U : ProverInstruments.Family R) (efficient : BitProtocol → Prop) (clocks : HonestClocks)
    (N : Verifiers) (rounds : V19SZKApproximateRepeats.RoundFamily (N.toWire codec (incoming I f)))
    (time : N.Verifier → ℕ → Message → ℕ → ℕ) : Prop where
  commitment : Commitment I f J
  efficientProtocol : efficient protocol
  honestTime : clocks.Polynomial protocol
  compactComplete : V19CompactCompleteness.Complete codec protocol D
  wireComplete : WireComplete D protocol
  security : ArgumentSecurity D (V19CompactGraph.falseRuns codec U.machines WireSoundness.verifier)
    (views I f D N rounds) protocol
  compiledViews : SourceSimulator.SecureWith (R := R) (views I f D N rounds) protocol id
  simulatorTime : SourceSimulator.Polynomial id time

variable (B : V19FairTapeMachine.Backend) (J : Interpreter)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original B d) f) {efficient : BitProtocol → Prop}
  (estimates : V19FiniteGateCompiler.Estimates) (honest : efficient (V19PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (inCode : V19FairTapeMachine.WidthCode F.input) (outCode : V19FairTapeMachine.WidthCode F.output)
  (hash : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
    (M := V19FairTapeMachine.original B d) J (V19SenderReflection.finiteFor I f J) (2*(V19CHVIdealBound.calibration (I := I) (f := f) ideal).constant))
  (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    V19InverterGateError.LocalCompilation I f J (V19SenderReflection.finiteFor I f J) ideal
      (fun w => V19FairTapeMachine.original B (fun n => d n+w n)) u sign k a)

include hf honest width inCode outCode estimates hash codes in
private theorem nativeSecurity :
    efficient protocol ∧ PerfectlyCorrect protocol ∧
      StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol ∧
      CollapseBinding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol :=
  V19InverterValidExecution.commitment I f J (V19SenderReflection.finiteFor I f J) ideal
    (V19FairTapeMachine.fairInput (B := B) hf.outputLength) width hf estimates honest hash
    (fun u sign k a => (V19SelectorWidthCode.attach I f inCode outCode width (codes u sign k a)).toCopy.averageCode)

private theorem compactOfNative {efficient : BitProtocol → Prop}
    (correct : PerfectlyCorrect protocol)
    (hide : StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol)
    (bind : CollapseBinding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol) :
    Commitment I f J :=
  ⟨(V19CompactPrograms.correct_iff codec protocol).2 correct,
    (V19CompactReceiver.hiding_iff (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
      protocol codec (incoming I f)).2 hide,
    (V19CompactPrograms.binding_compact codec protocol J efficient live).2 bind⟩

include hf honest width inCode outCode estimates hash codes in
/-- Compact commitment security independently of the NP compiler and simulator. -/
theorem commitment : efficient protocol ∧ Commitment I f J := by
  obtain ⟨fast,correct,hide,bind⟩ := nativeSecurity I f B J ideal hf estimates honest width inCode outCode hash codes
  exact ⟨fast,compactOfNative I f J (efficient := efficient) correct hide bind⟩

include hf honest width inCode outCode estimates hash codes in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
    (opening : V19NPApproximatePrefix.Compilation front.toReduction U gens lengths J I.wire f)
    (N : Verifiers) {G : SimulatorCost.GateSet}
    (sim : V19SZKForwardBackend.Canonical (N.toWire codec (incoming I f)) G protocol)
    {H : SimulatorCost.GateSet} (physical : V19SZKApproximateSimulator.Synthesis (H := H) sim.backend)
    (costs : physical.LocalCost) :
    Conclusion (I := I) (f := f) front.toReduction J (V19NPGenerator.install U gens) efficient
      (HonestArgumentCost.clocks front.toReduction cost) N physical.rounds
      (SourceSimulator.registerClock front.toReduction costs.clock).time := by
  let sem := V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient
  obtain ⟨fast,correct,hide,bind⟩ := nativeSecurity I f B J ideal hf estimates honest width inCode outCode hash codes
  have secure := V19CompactVerifier.approxSecureWith codec (incoming I f) N (B := sem) front.toReduction
    sim.backend.faithfulDilation physical.rounds hide physical.guarantee
  refine {
    commitment := compactOfNative I f J (efficient := efficient) correct hide bind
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
    simulatorTime := costs.sourceClock_polynomial front.toReduction }
  rw [V19CompactGraph.falseRuns_eq]
  exact (opening.realization front.toReduction U gens lengths J I.wire f).sound efficient correct bind

end
end OwfCommit.V19TrafficArgument
