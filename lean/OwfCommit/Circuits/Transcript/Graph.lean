import OwfCommit.Circuits.Transcript.GraphViews
import OwfCommit.Model.FixedExecution

/-!
# Physical, witness-free simulation of the repeated graph interaction

A single algorithm for each verifier receives the public graph, the
declared private dimension and the private register. No transcript,
witness or reference is supplied as additional input. The same
negligible bound works for all auxiliary and reference registers.
-/

namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction HamiltonianProtocol
open VerifierSimulation (TrueInput)
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm)
open CircuitSimulatorTrace (Realizes)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (schedule compiled_secure)
open MeasuredBranchSimulator (Measured rounds guarantee)
open MeasuredSimulator (Generated)
open InputSizedVerifier (native)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open TargetReductionEndpoint (publicIndex code)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable (P : BitProtocol) (alg : Device → Algorithm)
  (G : Generated native) (select : Device → Hardware)

/-- Exact implementation is stated on every graph, including public
inputs for which the statistical simulation statement has no premise. -/
structure GraphImplementation : Prop where
  equivalent : ∀ A, Device.Equivalent P A (select A)
  measured : Measured P G
  time : SimulatorCost.Polynomial alg Algorithm.clock
  circuits : ∀ A, FrontierCircuit.Simulation.Generated (alg A)
  joint : ∀ A n h (g : Graph h) d,
    Realizes (FrontierCircuit.Simulation.graph (alg A) n h g d)
      ((schedule native (rounds P G)).model.simulated (select A) P n h g d)

theorem graph_implementation (e : ∀ A, Device.Equivalent P A (select A))
    (m : Measured P G) :
    GraphImplementation P (fun A => CircuitSimulator.compile G (select A)) G select := by
  refine ⟨e,m,fun A => (CircuitSimulator.compile G (select A)).clock_poly,
    fun _ => FrontierCircuit.Simulation.generated _,?_⟩
  intro A n h g d
  rw [FrontierCircuit.Simulation.graph_eq]
  exact CircuitSimulator.graph_exact G (select A) P n h g d

def GraphBound : Prop :=
  ∀ (A : Device) (c k : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueInput), X.vertices ≤ c*(n+1)^k →
      (graphViews P A (alg A) n X).traceDistance ≤ ε n

namespace GraphImplementation

variable {P alg G select} (I : GraphImplementation P alg G select)

include I in
theorem distance (A : Device) (n : ℕ) (X : TrueInput) :
    (graphViews P A (alg A) n X).traceDistance =
      ((schedule native (rounds P G)).model.views P (select A) (select A) n X).traceDistance :=
  graph_distance_eq P A (alg A) n X (rounds P G) (select A)
    (I.equivalent A) (I.joint A n X.vertices X.graph X.privateDim)

include I in
theorem secure {B : SenderSemantics} (hide : StatisticallyHiding B.execution P) :
    GraphBound P alg := by
  intro A c k
  obtain ⟨ε,small,bound⟩ := compiled_secure native native.canonicalDilation
    (rounds P G) P hide (guarantee P G hide I.measured) (select A) c k
  exact ⟨ε,small,fun n X h => (I.distance A n X).trans_le (bound n X h)⟩

end GraphImplementation

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

theorem graph_measured : ∃ T : Generated native, Measured (protocol hf) T := by
  rw [← InputSizedVerifier.compact_toWire (publicIndex hf) (normalized hf).g]
  exact ⟨_,CoherentSimulationCore.measured (normalized hf).secure (code hf) (normalized hf).code⟩

theorem graph_certified :
    ∃ (F : Device → Algorithm) (T : Generated native) (q : Device → Hardware),
      GraphImplementation (protocol hf) F T q ∧ GraphBound (protocol hf) F := by
  obtain ⟨T,m⟩ := graph_measured hf
  obtain ⟨q,e⟩ := Device.compile hf
  have I := graph_implementation (protocol hf) T q e m
  exact ⟨_,T,q,I,I.secure (B := FixedExecution.sender)
    (FixedExecution.commitment hf).2.2.1⟩

theorem graph_secure :
    ∃ F : Device → Algorithm, SimulatorCost.Polynomial F Algorithm.clock ∧
      (∀ A, FrontierCircuit.Simulation.Generated (F A)) ∧
      ∀ (A : Device) (c k : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
        ∀ n (X : TrueInput), X.vertices ≤ c*(n+1)^k →
          (graphViews (protocol hf) A (F A) n X).traceDistance ≤ ε n := by
  obtain ⟨F,T,q,I,secure⟩ := graph_certified hf
  exact ⟨F,I.time,I.circuits,secure⟩

end
end OwfCommit.TranscriptCircuit
