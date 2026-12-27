import OwfCommit.Recording.Controller.Guard

/-! A finite controller is required only on publicly bounded requests. -/
namespace OwfCommit.RecorderControllerGuard

open RecorderControllerLocal (Measurements)
open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open RecorderControllerNative (Routines Operational slice trial slot)
open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening HeavyWorkspaceSender
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerLink
open PublicHashKey RecorderControllerErase RecorderControllerDriver RecorderControllerSetup
open HeavyParentInstrument ResponseSamplerDriver
open RepairOperation (Build Exact localPull ipull)
open TrialSubspace (Run)
open RootCircuitRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "W" => (installed G b).W
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Copy" => Fin ((S).copies.count n)
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n
local notation "E" => RootTerminalEstimate.Label (G.precision b)
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Ctrl" => G.circuit.Control


variable {p k l z : ℕ}

variable (ctrl : G.circuit.Control → Word) (L : ℕ)

structure Cells (p k l z : ℕ) where
  estimate : Short record L → Short ctrl L → Copy →
    Run (Option (Fin (Q).estimates)) (2^p) k l
  operation : Short record L → Short ctrl L → Copy → Fin (Q).estimates → Fin (Q).padded →
    Fin Seeds → Run Bool (2^p) k z
  root : Short record L → Short id L → Short ctrl L → Copy → Run E (2^p) k l
  repair : Short record L → Short id L → Short ctrl L → Copy → E →
    Run (Option (Bits (F.width n))) (2^p) k z

variable (small : (ctrl G.circuit.control).length ≤ 1) (A : Cells G b ctrl L p k l z)

def run : Measurements G b p k l z where
  estimate _ t u := A.estimate (trace L t) (limit ctrl G.circuit.control small L u)
  operation _ t u := A.operation (trace L t) (limit ctrl G.circuit.control small L u)
  root _ t w u := A.root (trace L t) (message L w) (limit ctrl G.circuit.control small L u)
  repair _ t w u := A.repair (trace L t) (message L w) (limit ctrl G.circuit.control small L u)

end
end OwfCommit.RecorderControllerGuard
