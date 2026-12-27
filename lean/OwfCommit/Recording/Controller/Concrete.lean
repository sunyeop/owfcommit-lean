import OwfCommit.Recording.Controller.Routines
import OwfCommit.Recording.Controller.Entrance
import OwfCommit.Opening.SenderCircuit.Law
import OwfCommit.Opening.SenderCircuit.Start
import OwfCommit.Extraction.SenderMemory.Dilation

/-! Insert the registered sender, its basis preparation and its one-word
send into the recorder. Neither operation requires a retained-bank circuit. -/
namespace OwfCommit.RecorderControllerConcrete

open ClassicalInteraction NativeSenderOpening ProverInstruments PublicHashKey
open MeasuredProgramPlan RecorderControllerSetup RecorderControllerNative RecorderControllerDriver
open ResponseSamplerMass SenderCircuitPlan
open TrialSubspace (Run)
open SenderMachine (width memory interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
  (P : BitProtocol) (A : SenderMachine.Program)

abbrev parameters :=
  PhysicalSender.parameters I f n h sign a
    (interpreter.circuit P A n) (SenderMemoryDilation.implementation P A n)

local notation "G" => parameters I f n h sign a P A
local notation "S" => ProtocolGrid.schedule I.wire f

variable (b : ℕ) {k s l r : ℕ} (bound : A.gates.fuel n ≤ k)
  (U : Routines (parameters I f n h sign a P A) b (width A n) k s l r)

def ordinary (j : ℕ) (t : Transcript) (u : Message) :
    Run (Option (Message × Message)) (memory A n) k 1 :=
  ⟨SenderCircuitPlan.send A n k j t u,SenderCircuitPlan.send_bounded A n k bound j t u⟩

def pieces : Pieces G b (width A n) k s 1 l r :=
  ⟨U,ordinary n A bound⟩

def operations := stages G b (pieces I f n h sign a P A b bound U)

abbrev embed : Fin (G).circuit.memory ↪ Fin (memory A n) := Function.Embedding.refl _

local notation "e" => embed I f n h sign a P A

theorem valid (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Correct G b (pieces I f n h sign a P A b bound U) e c :=
  ⟨ok,fun j _ t u => SenderCircuitLaw.live P A n k bound j t u⟩

theorem starts :
    Starts (rel G b (slice e) 0) (installed G b).circuit.initial
      (SenderCircuitPlan.initial A n k) 1 :=
  RecorderControllerEntrance.starts G b (slice e) _ (SenderCircuitStart.starts P A n k)

end
end OwfCommit.RecorderControllerConcrete
