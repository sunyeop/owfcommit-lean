import OwfCommit.Recording.Controller.Routines
import OwfCommit.Recording.RootCircuit.Scheduled

/-! The two clocks share one physical register and one gate bound. Their
only input programs are estimates and measured repairs. -/
namespace OwfCommit.RecorderControllerLocal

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

structure Measurements (p k l z : ℕ) where
  estimate : ℕ → Transcript → Ctrl → Copy →
    Run (Option (Fin (Q).estimates)) (2^p) k l
  operation : ℕ → Transcript → Ctrl → Copy → Fin (Q).estimates → Fin (Q).padded →
    Fin Seeds → Run Bool (2^p) k z
  root : ℕ → Transcript → Message → Ctrl → Copy → Run E (2^p) k l
  repair : ℕ → Transcript → Message → Ctrl → Copy → E → Run (Option (Bits (F.width n))) (2^p) k z

structure Fits (k : ℕ) : Prop where
  stop : Nat.clog 2 (Q).T ≤ k
  tape : (Q).T * Nat.clog 2 (Q).padded ≤ k
  seed : TreeSourceExtraction.fingerprintBits (d n) b ≤ k
  root : Nat.clog 2 W ≤ k

def ticks (T l z : ℕ) := 1 + (1 + (T*(l+(1+z))+l))

variable (P : Measurements G b p k l z)

def source (j : ℕ) (t : Transcript) (u : Ctrl) (i : Copy) :
    Build (Q).T (Q).padded (Q).estimates Seeds p k where
  positionBits := Nat.clog 2 (Q).T
  positionEq := RepairOperation.stop_power I f n a
  slotBits := Nat.clog 2 (Q).padded
  slotEq := RepairOperation.slot_power I f n
  seedBits := TreeSourceExtraction.fingerprintBits (d n) b
  seedEq := rfl
  estimate := (P.estimate j t u i).plan
  estimateTime := l
  operation y c g := (P.operation j t u i y c g).plan
  operationTime := z

def assemble (ok : Fits G b k) : Routines G b p k (ticks (Q).T l z) l z where
  stopBits := Nat.clog 2 W
  power := RootCircuitScheduled.stop_pow I f n a
  fit := ok.root
  source := source G b P
  source_fit j t u i := ⟨ok.stop,ok.tape,ok.seed,(P.estimate j t u i).bound,
    fun y c g => (P.operation j t u i y c g).bound⟩
  duration _ _ _ _ := rfl
  estimate := P.root
  repair := P.repair

end
end OwfCommit.RecorderControllerLocal
