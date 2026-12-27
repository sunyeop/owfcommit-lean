import OwfCommit.Transcripts.Simulation.Approximate
import OwfCommit.Transcripts.Simulation.Padding
import OwfCommit.Transcripts.Simulation.Copy
import OwfCommit.Circuits.Simulation.Simulator

/-!
# The physical simulator followed by a field readout

Compare the actual external log with the result of running the generated
simulator circuits and then reading a specified field of their output.
The simulator bound includes its original gate and generation costs. No
time bound for a general output measurement is asserted.
-/
namespace OwfCommit.TranscriptBridge
open Matrix ClassicalInteraction VerifiedSimulation RelationExecution
open ArgumentReduction OutputChannel CompiledViews CompactReceiver
open CircuitSimulator (Algorithm Implementation)
open CircuitSimulatorTrace (wires)
open scoped ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {K R} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
  (P : BitProtocol) (V : N.Verifier) (B : Algorithm) (n : ℕ) (X : TrueSample R)
  {m : ℕ} (δ : Update m) (a : Fin m) (field : Fin (2^wires X.privateDim) → Fin m)

local notation "A₀" => N.toWire F L
local notation "W₀" => model D (N.approxSchedule F L rounds).model
local notation "w₀" => sourceViews D A₀ V P n X δ a
local notation "v₀" => CircuitSimulator.views D W₀ P V B n X
local notation "C₀" => withReference (RetainedView.record field) X.referenceDim
local notation "E₀" => padLog X.privateDim m X.referenceDim

/-- The real execution logs observed messages on the wire. On the
simulated arm, run the circuits before performing the final measurement. -/
def circuitViews : ReceiverViews where
  dim := (2^wires X.privateDim*m)*X.referenceDim
  state
    | false => (E₀).apply ((w₀).state false)
    | true => (C₀).apply ((v₀).state true)
  positive
    | false => (E₀).apply_pos ((w₀).positive false)
    | true => (C₀).apply_pos ((v₀).positive true)
  normalized
    | false => ((E₀).trace_apply _).trans ((w₀).normalized false)
    | true => ((C₀).trace_apply _).trans ((v₀).normalized true)

variable (alg : N.Verifier → Algorithm)

theorem circuit_eq (H : Implementation D W₀ P id alg) :
    circuitViews D F L N rounds P V (alg V) n X δ a field =
      Channel.mapViews (predictedViews D F L N rounds P V n X δ a
        (restrictField X.privateDim field)) E₀ := by
  unfold circuitViews Channel.mapViews
  congr 1
  funext b
  cases b
  · rfl
  · change (C₀).apply ((CircuitSimulator.views D W₀ P V (alg V) n X).state true) = _
    have eq := H.joint V n X.statement X.privateDim X.initial
    have out := (congrArg jointToOperator eq).trans
      (CircuitSimulator.padding_apply _).symm
    exact (congrArg (C₀).apply out).trans
      (readout_padding field (((W₀).views P V V n X).state true))

/-- The qubit embedding and circuit implementation add no error to the
comparison with the original, externally logged real experiment. -/
theorem circuit_distance (H : Implementation D W₀ P id alg) :
    (circuitViews D F L N rounds P V (alg V) n X δ a field).traceDistance =
      (predictedViews D F L N rounds P V n X δ a (restrictField X.privateDim field)).traceDistance := by
  rw [circuit_eq D F L N rounds P V n X δ a field alg H]
  exact CircuitSimulator.isometry_distance _ _ _

/-- A single generated simulator circuit supports all subsequent field
measurements that predict the real log with negligible error. The accuracy
condition is tested on the actual logged state. Implementing an arbitrary
field measurement may incur an additional cost. -/
def CircuitLogs : Prop :=
  Implementation D W₀ P id alg ∧
  ∀ (V : N.Verifier) C k (e : ℕ → ℝ), Negligible (fun n => ENNReal.ofReal (e n)) →
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ m (δ : Update m) (a : Fin m) (field : Fin (2^wires X.privateDim) → Fin m),
        predictionError (restrictField X.privateDim field) (sourceReal D A₀ V P n X δ a) ≤ e n →
        (circuitViews D F L N rounds P V (alg V) n X δ a field).traceDistance ≤ ε n

theorem circuit_logs (H : Implementation D W₀ P id alg)
    (secure : SourceSimulator.SecureWith (R := R) W₀ P id) :
    CircuitLogs D F L N rounds P alg := by
  refine ⟨H,?_⟩
  intro V C k e small
  obtain ⟨ε,negl,h⟩ := approximate_bound D F L N rounds P V secure C k e small
  exact ⟨ε,negl,fun n X hx m δ a field good =>
    (circuit_distance D F L N rounds P V n X δ a field alg H).trans_le
      (h n X hx m δ a (restrictField X.privateDim field) good)⟩

/-- Apply the explicit compiler to the generated, measured rewind. -/
theorem compiled_logs (G : MeasuredSimulator.Generated A₀)
    (secure : SourceSimulator.SecureWith (R := R)
      (model D (N.approxSchedule F L (MeasuredBranchSimulator.rounds P G)).model) P id) :
    CircuitLogs D F L N (MeasuredBranchSimulator.rounds P G) P
      (CircuitSimulator.compile G) :=
  circuit_logs D F L N _ P _ (CircuitSimulator.compact D P F L N G) secure

/-- When the record is stored in a specified set of output wires,
the readout can itself use the same finite alphabet. It adds one CNOT
sweep per reported bit and measures only the new wires. The wire list
is a parameter, so any cost of computing that list is separate. -/
theorem CircuitLogs.selected (H : CircuitLogs D F L N rounds P alg) (C k : ℕ)
    (e : ℕ → ℝ) (small : Negligible (fun n => ENNReal.ofReal (e n))) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ l (δ : Update (2^l)) (a : Fin (2^l)) (pick : Fin l → Fin (wires X.privateDim)),
        predictionError (restrictField X.privateDim (Copy.field pick))
          (sourceReal D A₀ V P n X δ a) ≤ e n →
        let v := circuitViews D F L N rounds P V (alg V) n X δ a (Copy.field pick)
        v.traceDistance ≤ ε n ∧
        (Copy.circuit pick).size ≤ l * (10 * (wires X.privateDim+l+1)^3) ∧
        v.state true = (withReference (Copy.channel pick) X.referenceDim).apply
          ((CircuitSimulator.views D W₀ P V (alg V) n X).state true) := by
  obtain ⟨ε,negl,h⟩ := H.2 V C k e small
  refine ⟨ε,negl,?_⟩
  intro n X hx l δ a pick good
  refine ⟨h n X hx _ δ a (Copy.field pick) good,Copy.circuit_size pick,?_⟩
  rw [Copy.channel_eq]
  rfl

end
end OwfCommit.TranscriptBridge
