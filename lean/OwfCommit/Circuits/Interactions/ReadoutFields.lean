import OwfCommit.Circuits.Interactions.Readout
import OwfCommit.Circuits.Ancillas.Log

/-!
# One simulator for all polynomially computable private fields

The readout has its own cost, including its gate printer. Its choice
may depend on the desired field, independent of the choice of simulator.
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


open FrontierCircuit (Device)
open FrontierCircuit.Simulation (Physical)
open SharedOpeningProgram (Hardware)
open InputSizedVerifier (native)
open SZKApproximateRepeats (RoundFamily)

def Fields : Prop :=
  ∀ {w : ℕ → ℕ} (g : FunctionFamily w), Evaluated g →
    ∃ T : Meter g, Efficient D F L N rounds P alg T

theorem fields (H : CircuitLogs D F L N rounds P alg) : Fields D F L N rounds P alg := by
  intro _ g e
  obtain ⟨T⟩ := compile g e
  exact ⟨T,efficient D F L N rounds P alg H T⟩

variable (S : RoundFamily native) (s : Device → Hardware)

section
open AdaptiveVerifier (Family select compact views Logged)

def OriginalFields : Prop :=
  ∃ B : Device → Algorithm,
    Physical D (views D S s) P (select s) (B ∘ Family.target) ∧
    Fields D F L (compact F L) (fun A => S (select s A)) P (B ∘ Family.target)

theorem original (H : Logged D F L S P s) : OriginalFields D F L P S s := by
  obtain ⟨B,b,h⟩ := H.2
  exact ⟨B,b,fields D F L _ _ P _ h⟩

end

section
open FreshAncilla (Family select compact views Logged)

def FreshFields : Prop :=
  ∃ B : Device → Algorithm,
    Physical D (views D S s) P (select s) (B ∘ Family.target) ∧
    Fields D F L (compact F L) (fun A => S (select s A)) P (B ∘ Family.target)

theorem fresh (H : Logged D F L S P s) : FreshFields D F L P S s := by
  obtain ⟨B,b,h⟩ := H.2
  exact ⟨B,b,fields D F L _ _ P _ h⟩

end

section
open FrontierCircuit.Device (compact views Logged)

def DeviceFields : Prop :=
  ∃ B : Device → Algorithm,
    Physical D (views D S s) P s (B) ∧
    Fields D F L (compact F L) (fun A => S (s A)) P (B)

theorem device (H : Logged D F L S P s) : DeviceFields D F L P S s := by
  obtain ⟨B,b,h⟩ := H.2
  exact ⟨B,b,fields D F L _ _ P _ h⟩

end

end
end OwfCommit.CircuitReadout
