import OwfCommit.Theorems
import OwfCommit.Transcripts.Simulation.Circuit

/-!
# Simulation with a separate transcript of public messages

An observer records the wire events even when the verifier erases its
copy. Statistical hiding gives a finite-dimensional simulator for the
whole record. Its construction may use an arbitrary dilation and a finite
table of transcript prefixes.

The generated simulator for the retained view can also report a log if a
measurement of the real retained state predicts that log with negligible
error. The cost of implementing an arbitrary prediction measurement is
separate from the simulator's running time.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open OutputChannel CompiledViews CompactReceiver
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 3200
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section General
variable {K R} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
  (P : BitProtocol)
local notation "A₀" => N.toWire F L
local notation "W₀" => model D (N.approxSchedule F L rounds).model

/-- The full log has a witness-free statistical simulation. Discarding the
real log recovers the verifier's joint state with its reference, and
replaying the events reconstructs any finite deterministic log update.
The last two clauses describe exact and approximate recovery from the
retained view when a suitable field measurement is available. -/
structure Logs : Prop where
  statistical : ∀ C k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ (V : N.Verifier) n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      (fullViews A₀ V P n D X).traceDistance ≤ ε n
  simulated : ∀ (V : N.Verifier) n (X : TrueSample R),
    let B := fullLog A₀ V P n D X.statement X.privateDim
    (fullViews A₀ V P n D X).state true =
      simulate D A₀ V P n X.statement X.privateDim X.referenceDim X.initial B.update B.initial
  marginal : ∀ (V : N.Verifier) n (X : TrueSample R),
    let B := logFor A₀ V P n D X
    (withReference (discard X.privateDim B.width) X.referenceDim).apply
      ((fullViews A₀ V P n D X).state false) = ((W₀).views P V V n X).state false
  replay : ∀ (V : N.Verifier) n (X : TrueSample R) m (δ : Update m) (a : Fin m),
    let B := logFor A₀ V P n D X
    sourceReal D A₀ V P n X δ a =
      ∑ b : Fin B.width,
        attach (feed δ a (B.decode b)) (sector b b (fullReal A₀ V P n D X))
  retained : ∀ (V : N.Verifier) C k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ m (δ : Update m) (a : Fin m) (label : Fin X.privateDim → Fin m),
        Decodes label (sourceReal D A₀ V P n X δ a) →
        let u := Channel.mapViews ((W₀).views P V V n X)
          (withReference (RetainedView.record label) X.referenceDim)
        u.state false = (sourceViews D A₀ V P n X δ a).state false ∧
          u.traceDistance ≤ ε n
  approximate : ∀ (V : N.Verifier) C k (e : ℕ → ℝ),
    Negligible (fun n => ENNReal.ofReal (e n)) →
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ m (δ : Update m) (a : Fin m) (label : Fin X.privateDim → Fin m),
        predictionError label (sourceReal D A₀ V P n X δ a) ≤ e n →
        (predictedViews D F L N rounds P V n X δ a label).traceDistance ≤ ε n

/-- Statistical hiding handles the full record. Security of the retained
simulator supplies the separate guarantees for records predictable from
private memory. -/
theorem logs_of_hiding_and_simulation {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (secure : SourceSimulator.SecureWith (R := R) W₀ P id) :
    Logs D F L N rounds P := by
  refine {
    statistical := ?_
    simulated := fun V n X => full_simulated A₀ V P n D X
    marginal := fun V n X =>
      compact_marginal D F L N rounds P V n X (logFor A₀ V P n D X).update
        (logFor A₀ V P n D X).initial
    replay := fun V n X => replay A₀ V P n D X
    retained := fun V => retained_bound D F L N rounds P V secure
    approximate := fun V => approximate_bound D F L N rounds P V secure }
  intro C k
  obtain ⟨ε,small,h⟩ := full_bound D hide C k
  exact ⟨ε,small,h A₀⟩
end General

open TargetReductionEndpoint (publicIndex code costs)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open ArgumentImplementationAvailable SharedOpeningProgram
open HonestImplementationTiming (Efficient)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "S₀" => MeasuredBranchSimulator.rounds P₀ G₀

/-- A single compiler witnesses the NP argument, post-processing of retained
memory, statistical simulation of the full log, and circuit simulation
followed by readout of a predictable log. -/
def Argument (R : Relation) : Prop :=
  ∃ D : Compiler R,
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction
      SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀ S₀
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time ∧
    RetainedView.Readouts (R := R) (TrafficArgument.views I₀ g₀ D.toBinary.toReduction N₀ S₀)
      (protocol hf) id ∧
    Logs D.toBinary.toReduction (TrafficCalendar.codec (I₀).wire g₀)
      (TrafficArgument.incoming I₀ g₀) N₀ S₀ (protocol hf) ∧
    CircuitLogs D.toBinary.toReduction (TrafficCalendar.codec (I₀).wire g₀)
      (TrafficArgument.incoming I₀ g₀) N₀ S₀ (protocol hf)
      (CircuitSimulator.compile
        (A := (N₀).toWire (TrafficCalendar.codec (I₀).wire g₀)
          (TrafficArgument.incoming I₀ g₀)) G₀)

/-- Add the transcript guarantees while keeping the compiler, the retained
simulator and their time bounds fixed. -/
theorem extend {R : Relation} (h : RetainedView.Argument hf R) : Argument hf R := by
  obtain ⟨D,H,readouts⟩ := h
  exact ⟨D,H,readouts,logs_of_hiding_and_simulation _ _ _ _ _ _ (B := FixedExecution.sender)
    (FixedExecution.commitment hf).2.2.1 H.compiledViews,
    compiled_logs D.toBinary.toReduction (TrafficCalendar.codec (I₀).wire g₀)
      (TrafficArgument.incoming I₀ g₀) N₀ (protocol hf) G₀ H.compiledViews⟩

/-- The NP argument with transcript guarantees for every verifier in the
model. Full statistical logging places no storage condition on the
verifier's private memory. -/
theorem argument (R : Relation) (hR : MachineNP.IsNP R) : Argument hf R :=
  extend hf (Theorems.np_argument_with_readouts hf R hR)

end
end OwfCommit.TranscriptBridge
