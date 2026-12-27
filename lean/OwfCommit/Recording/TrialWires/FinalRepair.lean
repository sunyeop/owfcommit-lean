import OwfCommit.Recording.TrialWires.FinalWire
import OwfCommit.Recording.TrialSubspace.Native
import OwfCommit.Recording.ResponseSampler.Label

/-! The installed repair uses the original coarse record even when
the outer resolver checks the completed triangular transcript. -/
namespace OwfCommit.TrialWireFinalSingleton

open ClassicalInteraction Matrix RepairOperation PublicHashKey
open NativeSenderOpening
open RecorderControllerSetup (installed)
open TrialSubspace.Bank (slotRepair)
open TrialSubspace (sourceAccept)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  UniformEstimateRepair.repair UniformEstimateCutoff.pairs RepairOperation.ipull
  HeavyInstalledEstimate.estimateAt HeavySourceEstimate.estimator
  UniformEstimateRepair.damage HeavyWorkspaceSender.instrument
  TrialSubspace.Bank.Factors

private theorem localRepair {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F)
    (f : FunctionFamily d) (C : Circuit) (n : ℕ)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    (sign : Bool) (m b z : ℕ) (U : Instrument (HeavyFreshTrial.Opened I f n) C.memory)
    (fuel : ℕ) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript)
    (u : C.Control) (y : Fin (2*(m+1)+1)) (r : Fin z) (s : ResponseSamplerLabel.Seed (d n) b) :
    UniformEstimateRepair.nativeLocal I f C n h sign m b z U fuel i t u y r s =
      slotRepair U (HeavyInstalledEstimate.estimateAt I f C n h sign m i t u)
        (ResponseSamplerLabel.read I f n b r s)
        (sourceAccept m fuel y) fuel := rfl

open private OwfCommit.HeavyPublicRecorder.padPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (u : (((G.setup b).input b).native).circuit.Control)

local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "J" => RecorderControllerNative.trial G b i t u
local notation "pairs" => UniformEstimateCutoff.pairs (G.precision b)

theorem sameRepair (y : Fin (2*(pairs+1)+1)) (r : Fin (OwfCommit.HeavyPublicRecorder.padPred I f n + 1))
    (s : ResponseSamplerLabel.Seed (d n) b) :
    (X).repair i t u y r s = slotRepair J ((X).estimate i t u)
      (ResponseSamplerLabel.read I f n b r s)
      (sourceAccept pairs (G.precision b) y) (G.precision b) :=
  localRepair I f (X).circuit n h sign pairs b _ J (G.precision b) i t u y r s

end
end OwfCommit.TrialWireFinalSingleton
