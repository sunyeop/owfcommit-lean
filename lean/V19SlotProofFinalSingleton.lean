import V19SlotProofFinalWire
import V19FinishProofLabel
import V19GaugeProofNative

/-! Concrete calibration with a singleton public environment.
Translate the public binary ordering only at the lookup boundary. -/
namespace OwfCommit.V19SlotProofFinalSingleton

open ClassicalInteraction Matrix V19MotionProof V19PublicKey
open V19RecordProofSetup (installed)
open V19FinishProof (checkedSlot localWitness Works)
open V19GaugeProof.Bank (Factors up label active slotRepair)
open SourceStopExecution.Recorder (Record)
open NativeIHSource InteractiveHashing
open V19HeavyFreshTrial (Opened)
open V19HeavyValidOpenings (accepted index image)
open private OwfCommit.V19HeavyValidOpenings.valueAt from V19HeavyValidOpenings
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 280000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b
local notation "Idx" => V19ProtectedMiss.indicesAt n
local notation "Sites" => V19ProtectedMiss.sitesAt I f n
local notation "Fp" => (V19SourceExtraction.fingerprints (d n) b)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (q : V19CHVWireOracle.Coordinate (installed G b).circuit)
  (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n)))

local notation "P" => V19OperationalPooledCHV.program X c j ctx
local notation "i" => (V19MarkedDecomposition.componentCopies S n c j)
local notation "J" => V19RecordProofNative.trial G b i q.1 q.2
local notation "L" => V19RecordProofNative.slot G b i q.1 q.2
local notation "K" => checkedSlot G b c j ctx θ p τ q
local instance : Nonempty (Fin (Fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < Seeds; positivity⟩⟩

open V19SlotProofFinalWire (bank works)
open V19SlotProofFinalLabels (criterion original selected result)
open V19SlotProofFinalController (Pair program)
open V19SlotProofFinalCalibrate (Calibrated)
open V19SlotProofFinalRead (slice)
open V19UniformEstimateRepair (damage repair)
open V19TrialDilation (forward)
open V19GaugeProof (duration source sourceAccept)
open V19FinishProof (checkedRead fullAnswer)

local notation "count" => V19UniformEstimateCutoff.pairs (G.precision b)
local notation "test" => sourceAccept count (G.precision b)
local notation "solo" => PMF.pure (0 : Fin 1)

def pick (z : Fin Idx) : Bool :=
  decide (lookupIndex (V19FiniteGateSet.basis (V19Parameters.output n 0)).symm τ z = target)

private theorem pick_basis {m k : ℕ} (t : PublicTranscript m k) (goal : Bits (k + m)) :
    (fun z => decide (lookupIndex (V19FiniteGateSet.basis k).symm t z = goal)) =
    (fun z => decide (lookupIndex (PermutationDecoder.binary k).symm t z = goal)) := by
  rw [show V19FiniteGateSet.basis k = PermutationDecoder.binary k from V19NPFastBinary.binary_eq k]

theorem pick_eq : pick (d := d) (n := n) τ target = criterion G b c j solo τ target :=
  pick_basis τ target

end
end OwfCommit.V19SlotProofFinalSingleton
