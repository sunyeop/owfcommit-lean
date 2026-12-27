import OwfCommit.Recording.TrialWires.FinalWire
import OwfCommit.Extraction.CandidateCheck.Label
import OwfCommit.Recording.TrialSubspace.Native

/-! Concrete calibration with a singleton public environment.
Translate the public binary ordering only at the lookup boundary. -/
namespace OwfCommit.TrialWireFinalSingleton

open ClassicalInteraction Matrix RepairOperation PublicHashKey
open RecorderControllerSetup (installed)
open CandidateCheck (checkedSlot localWitness Works)
open TrialSubspace.Bank (Factors up label active slotRepair)
open SourceStopExecution.Recorder (Record)
open NativeIHSource InteractiveHashing
open HeavyFreshTrial (Opened)
open HeavyValidOpenings (accepted index image)
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 280000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Idx" => ProtectedMiss.indicesAt n
local notation "Sites" => ProtectedMiss.sitesAt I f n
local notation "Fp" => (TreeSourceExtraction.fingerprints (d n) b)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (q : CHVWireOracle.Coordinate (installed G b).circuit)
  (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n)))

local notation "P" => OperationalPooledCHV.program X c j ctx
local notation "i" => (MarkedDecomposition.componentCopies S n c j)
local notation "J" => RecorderControllerNative.trial G b i q.1 q.2
local notation "L" => RecorderControllerNative.slot G b i q.1 q.2
local notation "K" => checkedSlot G b c j ctx θ p τ q
local instance : Nonempty (Fin (Fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < Seeds; positivity⟩⟩

open TrialWireFinalWire (bank works)
open TrialWireFinalLabels (criterion original selected result)
open TrialWireFinalController (Pair program)
open TrialWireFinalCalibrate (Calibrated)
open TrialWireFinalRead (slice)
open UniformEstimateRepair (damage repair)
open TrialDilation (forward)
open TrialSubspace (duration source sourceAccept)
open CandidateCheck (checkedRead fullAnswer)

local notation "count" => UniformEstimateCutoff.pairs (G.precision b)
local notation "test" => sourceAccept count (G.precision b)
local notation "solo" => PMF.pure (0 : Fin 1)

def pick (z : Fin Idx) : Bool :=
  decide (lookupIndex (FiniteGateSet.basis (ThresholdParameters.output n 0)).symm τ z = target)

private theorem pick_basis {m k : ℕ} (t : PublicTranscript m k) (goal : Bits (k + m)) :
    (fun z => decide (lookupIndex (FiniteGateSet.basis k).symm t z = goal)) =
    (fun z => decide (lookupIndex (PermutationDecoder.binary k).symm t z = goal)) := by
  rw [show FiniteGateSet.basis k = PermutationDecoder.binary k from NPFastBinary.binary_eq k]

theorem pick_eq : pick (d := d) (n := n) τ target = criterion G b c j solo τ target :=
  pick_basis τ target

end
end OwfCommit.TrialWireFinalSingleton
