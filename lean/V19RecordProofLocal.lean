import V19RecordProofRoutines
import V19FreshProofScheduled

/-! The two clocks share one physical register and one gate bound. Their
only input programs are estimates and measured repairs. -/
namespace OwfCommit.V19RecordProofLocal

open V19RecordProofNative (Routines Operational slice trial slot)
open Matrix ClassicalInteraction V19RetainedWorkspace V19HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening V19HeavyWorkspaceSender
open V19FlowProofPlan V19ResponderProofLink V19RecordProofLink
open V19PublicKey V19RecordProofErase V19RecordProofDriver V19RecordProofSetup
open V19HeavyParentInstrument V19ResponderProofDriver
open V19MotionProof (Build Exact localPull ipull)
open V19GaugeProof (Run)
open V19FreshProofRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19PublicModel.positive from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "W" => (installed G b).W
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Copy" => Fin ((S).copies.count n)
local notation "H" => (V19PublicTheorem.protocol I.wire f).rounds n
local notation "E" => V19RootTerminalEstimate.Label (G.precision b)
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b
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
  seed : V19SourceExtraction.fingerprintBits (d n) b ≤ k
  root : Nat.clog 2 W ≤ k

def ticks (T l z : ℕ) := 1 + (1 + (T*(l+(1+z))+l))

variable (P : Measurements G b p k l z)

def source (j : ℕ) (t : Transcript) (u : Ctrl) (i : Copy) :
    Build (Q).T (Q).padded (Q).estimates Seeds p k where
  positionBits := Nat.clog 2 (Q).T
  positionEq := V19MotionProof.stop_power I f n a
  slotBits := Nat.clog 2 (Q).padded
  slotEq := V19MotionProof.slot_power I f n
  seedBits := V19SourceExtraction.fingerprintBits (d n) b
  seedEq := rfl
  estimate := (P.estimate j t u i).plan
  estimateTime := l
  operation y c g := (P.operation j t u i y c g).plan
  operationTime := z

def assemble (ok : Fits G b k) : Routines G b p k (ticks (Q).T l z) l z where
  stopBits := Nat.clog 2 W
  power := V19FreshProofScheduled.stop_pow I f n a
  fit := ok.root
  source := source G b P
  source_fit j t u i := ⟨ok.stop,ok.tape,ok.seed,(P.estimate j t u i).bound,
    fun y c g => (P.operation j t u i y c g).bound⟩
  duration _ _ _ _ := rfl
  estimate := P.root
  repair := P.repair

end
end OwfCommit.V19RecordProofLocal
