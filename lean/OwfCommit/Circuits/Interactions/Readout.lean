import OwfCommit.Circuits.Interactions.ReadoutChannel
import OwfCommit.Circuits.Interactions.ReadoutBudget
import OwfCommit.Circuits.Adaptive.Log

/-!
# Efficient simulation of any efficiently readable record

The same physical simulator works for every generated field. The
additional time bound includes writing and running the extraction circuit.
The prediction hypothesis concerns only the real wire log.
-/
namespace OwfCommit.CircuitReadout
open TranscriptBridge (CircuitLogs circuitViews Update sourceReal predictionError restrictField)
open CanonicalCircuit (Evaluated)
open Matrix ClassicalInteraction VerifiedSimulation RelationExecution
open ArgumentReduction OutputChannel CompiledViews CompactReceiver
open CircuitSimulator (Algorithm Implementation)
open CircuitSimulatorTrace (wires)
open scoped ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 770000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {K R} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
  (P : BitProtocol) (alg : N.Verifier → Algorithm)
  {d : ℕ → ℕ} {f : FunctionFamily d}

local notation "A₀" => N.toWire F L
local notation "W₀" => model D (N.approxSchedule F L rounds).model
local notation "simClock" => (SourceSimulator.registerClock D Algorithm.clock).time

structure Efficient (T : Meter f) : Prop where
  cost : SourceSimulator.Polynomial alg (fun B n x m => simClock B n x m + T.charge (wires m))
  accurate : ∀ (V : N.Verifier) C k (e : ℕ → ℝ),
    Negligible (fun n => ENNReal.ofReal (e n)) →
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      let p := wires X.privateDim
      ∀ (δ : Update (2^d p)) (a : Fin (2^d p)),
        predictionError (restrictField X.privateDim (field f p))
          (sourceReal D A₀ V P n X δ a) ≤ e n →
        let actual := circuitViews D F L N rounds P V (alg V) n X δ a (field f p)
        let simulated := CircuitSimulator.views D W₀ P V (alg V) n X
        actual.state true = read p T.block (r := X.referenceDim) (simulated.state true) ∧
          actual.traceDistance ≤ ε n

theorem efficient (H : CircuitLogs D F L N rounds P alg) (T : Meter f) :
    Efficient D F L N rounds P alg T := by
  refine ⟨T.total H.1.time,?_⟩
  intro V c k e small
  obtain ⟨ε,s,h⟩ := H.2 V c k e small
  refine ⟨ε,s,?_⟩
  intro n X len p δ a predict actual simulated
  exact ⟨(joint p T.implementation (r := X.referenceDim) (simulated.state true)).symm,
    h n X len _ δ a (field f p) predict⟩

open FrontierCircuit (Device)
open FrontierCircuit.Simulation (Physical)
open SharedOpeningProgram (Hardware)
open InputSizedVerifier (native)
open SZKApproximateRepeats (RoundFamily)
open AdaptiveVerifier (Family compact views select Logged)

theorem adaptive {S : RoundFamily native} {s : Device → Hardware}
    (H : Logged D F L S P s) :
    ∃ B : Device → Algorithm,
      Physical D (views D S s) P (select s) (B ∘ Family.target) ∧
      ∀ {w : ℕ → ℕ} (g : FunctionFamily w), Evaluated g →
      ∃ T : Meter g, Efficient D F L (compact F L) (fun A => S (select s A)) P
        (B ∘ Family.target) T := by
  obtain ⟨B,b,h⟩ := H.2
  refine ⟨B,b,?_⟩
  intro w g e
  obtain ⟨T⟩ := compile g e
  exact ⟨T,efficient D F L _ _ _ _ h T⟩

end
end OwfCommit.CircuitReadout
