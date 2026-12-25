import V19SlotProofFinalWire
import V19GaugeProofNative
import V19ResponderProofLabel

/-! The installed repair uses the original coarse record even when
the outer resolver checks the completed triangular transcript. -/
namespace OwfCommit.V19SlotProofFinalSingleton

open ClassicalInteraction Matrix V19MotionProof V19PublicKey
open NativeSenderOpening
open V19RecordProofSetup (installed)
open V19GaugeProof.Bank (slotRepair)
open V19GaugeProof (sourceAccept)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19FiniteGateCompiler.precision
  V19UniformEstimateRepair.repair V19UniformEstimateCutoff.pairs V19MotionProof.ipull
  V19HeavyInstalledEstimate.estimateAt V19HeavySourceEstimate.estimator
  V19UniformEstimateRepair.damage V19HeavyWorkspaceSender.instrument
  V19GaugeProof.Bank.Factors

private theorem localRepair {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F)
    (f : FunctionFamily d) (C : Circuit) (n : ℕ)
    (h : (V19Grid.schedule I.wire f).normal n = true)
    (sign : Bool) (m b z : ℕ) (U : Instrument (V19HeavyFreshTrial.Opened I f n) C.memory)
    (fuel : ℕ) (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (t : Transcript)
    (u : C.Control) (y : Fin (2*(m+1)+1)) (r : Fin z) (s : V19ResponderProofLabel.Seed (d n) b) :
    V19UniformEstimateRepair.nativeLocal I f C n h sign m b z U fuel i t u y r s =
      slotRepair U (V19HeavyInstalledEstimate.estimateAt I f C n h sign m i t u)
        (V19ResponderProofLabel.read I f n b r s)
        (sourceAccept m fuel y) fuel := rfl

open private OwfCommit.V19HeavyPublicRecorder.padPred from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (t : Transcript) (u : (((G.setup b).input b).native).circuit.Control)

local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "J" => V19RecordProofNative.trial G b i t u
local notation "pairs" => V19UniformEstimateCutoff.pairs (G.precision b)

theorem sameRepair (y : Fin (2*(pairs+1)+1)) (r : Fin (OwfCommit.V19HeavyPublicRecorder.padPred I f n + 1))
    (s : V19ResponderProofLabel.Seed (d n) b) :
    (X).repair i t u y r s = slotRepair J ((X).estimate i t u)
      (V19ResponderProofLabel.read I f n b r s)
      (sourceAccept pairs (G.precision b) y) (G.precision b) :=
  localRepair I f (X).circuit n h sign pairs b _ J (G.precision b) i t u y r s

end
end OwfCommit.V19SlotProofFinalSingleton
