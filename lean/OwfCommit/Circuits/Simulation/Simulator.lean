import OwfCommit.Circuits.Simulation.SimulatorViews
import OwfCommit.Circuits.Simulation.SimulatorReconstruct
import OwfCommit.Circuits.Simulation.SimulatorTag
import OwfCommit.Protocol.Traffic.TrafficArgument

/-!
# Uniform physical circuits for the measured simulator

The public reduction is fixed. One pair of finite generators per verifier
describes the round circuits across every security parameter and graph.
Their joint action on a padded private register is exactly that of the
measured simulator. The error bound against the real verifier is inherited
with no additional loss, including after any local readout.
-/
namespace OwfCommit.CircuitSimulator

open ArgumentReduction ArgumentTheorem ClassicalInteraction OutputChannel RelationExecution
open CircuitSimulatorTrace (wires Realizes)
open MeasuredSimulator (Generated)
open MeasuredBranchSimulator (rounds)
open CircuitSimulatorSource (tagged write column tagCharge physical_write)
open scoped ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

variable {K R} (D : WitnessPreservingReduction K R)

section Transfer

variable (W : RelationViewModel) (P : BitProtocol)
  (choose : W.Verifier → W.Simulator) (B : W.Verifier → Algorithm)

/-- The exact implementation statement quantifies over *all* inputs.
Only the subsequent zero-knowledge bound needs true samples. -/
structure Implementation : Prop where
  joint : ∀ V n x d, Realizes ((B V).source D n x d) (W.simulated (choose V) P n x d)
  time : SourceSimulator.Polynomial B (SourceSimulator.registerClock D Algorithm.clock).time

def SecureWith : Prop :=
  ∀ V c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c * (n+1)^k →
      let v := views D W P V (B V) n X
      v.traceDistance ≤ ε n ∧
      ∀ e (C : Channel (2^wires X.privateDim) e),
        (Channel.mapViews v (CompiledViews.withReference C X.referenceDim)).traceDistance ≤ ε n

def Certified : Prop :=
  ∃ A : W.Verifier → Algorithm, Implementation D W P choose A ∧ SecureWith D W P A

variable {D W P choose B}

/-- A separate length-generated controller can prepare the public tag
with one X location on each fresh wire. Its full charge, including the
classical generator and inactive locations, also fits the source bound. -/
theorem Implementation.tag (H : Implementation D W P choose B) :
    ∃ T : CircuitSimulatorDriver.Decoder,
      T.run = SourceSimulator.tagBits ∧
      (∀ x d (pos : 0 < d),
        write x pos =
          fun (i : Fin (2^wires (tagged x d))) (j : Fin (2^wires d)) =>
            column (T.run x) i.val j.val) ∧
      SourceSimulator.Polynomial B (fun A n x d =>
        (SourceSimulator.registerClock D Algorithm.clock).time A n x d + tagCharge T x) := by
  obtain ⟨T,eq⟩ := CircuitSimulatorSource.tag_decoder
  refine ⟨T,eq,?_,CircuitSimulatorSource.full_time T H.time⟩
  intro x d pos
  rw [eq]
  exact physical_write x pos

theorem Implementation.distance (H : Implementation D W P choose B)
    (V : W.Verifier) (n : ℕ) (X : TrueSample R) :
    (views D W P V (B V) n X).traceDistance =
      (W.views P V (choose V) n X).traceDistance :=
  distance_eq D W P V (B V) n X (choose V) (H.joint V n X.statement X.privateDim)

theorem Implementation.secure (H : Implementation D W P choose B)
    (h : SourceSimulator.SecureWith (R := R) W P choose) :
    SecureWith D W P B := by
  intro V c k
  obtain ⟨ε,small,bound⟩ := h V c k
  refine ⟨ε,small,?_⟩
  intro n X len v
  have base : v.traceDistance ≤ ε n := (H.distance V n X).trans_le (bound n X len)
  exact ⟨base,fun _ _ => (Channel.traceDistance_mapViews_le _ _).trans base⟩

end Transfer

section Compact

variable (P : BitProtocol) {Hs Ms : ℕ → Type}
  (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms) (G : Generated (N.toWire F L))

local notation "model" => CompiledViews.model D (N.approxSchedule F L (rounds P G)).model

theorem compact : Implementation D model P id (compile G) := by
  refine ⟨?_,source_polynomial G D⟩
  intro V n x d
  exact CircuitSimulatorSource.present_exact x
    (graph_exact G V P n (D.target n x).vertices (D.target n x).graph
      (CircuitSimulatorSource.tagged x d))

theorem certified (h : SourceSimulator.SecureWith (R := R) model P id) :
    Certified D model P id :=
  ⟨compile G,compact D P F L N G,(compact D P F L N G).secure h⟩

end Compact

section Traffic

variable {D} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : PublicHashKey.Index F}
  {f : FunctionFamily d} {J : NativeSenderOpening.Interpreter}
  {U : ProverInstruments.Family R} {efficient : BitProtocol → Prop}
  {clocks : HonestClocks} {N : TrafficArgument.Verifiers}
  {time : N.Verifier → ℕ → Message → ℕ → ℕ}

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "F₀" => TrafficCalendar.codec I.wire f
local notation "L₀" => TrafficArgument.incoming I f

/-- Keep the original compiler, public traffic and malicious verifier.
The simulator time in the premise need not cover the new arrays, since
their complete clock is bounded separately. -/
theorem of_conclusion (G : Generated (N.toWire F₀ L₀))
    (h : TrafficArgument.Conclusion I f D J U efficient clocks N (rounds P₀ G) time) :
    Certified D (TrafficArgument.views I f D N (rounds P₀ G)) P₀ id :=
  certified D P₀ F₀ L₀ N G h.compiledViews

end Traffic
end
end OwfCommit.CircuitSimulator
