import V19EndLiftProofSourceCut
import V19FreshProofScheduled

/-! The root callback on the scheduled retained workspace induces a
finite instrument on the original sender, also for non-reached controls. -/
namespace OwfCommit.V19EndLiftProofSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open V19HeavyWorkspaceSender V19GaugeProof.Bank V19PublicKey V19MotionProof
open V19FlowProofPlan V19FreshProofDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision
  V19MotionProof.ipull RecorderInstrument.Plan.liveStopped lower Factors

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyPublicRecorder.trialPred from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "W₀" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Copy" => Fin ((S).copies.count n)


abbrev bank := retainedLayout (G.trial none) W₀ G.rootRef
abbrev output := Layout.product G.circuit.output (retainedCount (G.trial none) W₀ G.rootRef)
abbrev zero := retainedBlank (G.trial none) W₀ G.rootRef G.rootReference
abbrev stopped (i : Copy) (t : Transcript) (m : Message) (c : G.circuit.Control) :=
  (V19FreshProofScheduled.installedRoot G b i t m c).liveStopped W₀

def root (i : Copy) (t : Transcript) (m : Message) (c : G.circuit.Control) :=
  lower (bank G) (zero G) (stopped G b i t m c)

theorem root_factor (i : Copy) (t : Transcript) (m : Message) (c : G.circuit.Control) :
    Factors (bank G) (root G b i t m c) (stopped G b i t m c) := by
  unfold root stopped
  rw [V19FreshProofScheduled.installedRoot_eq G b i t m c]
  exact stop (G.trial (V19CommonPhysicalRoot.select I f G.circuit n i t m c)) W₀ G.rootRef
    (G.estimate b (V19CommonPhysicalRoot.select I f G.circuit n i t m c)) (G.raw b)
    (V19PublicRepairSchedule.η (G.precision b)/2) (G.precision b) G.rootReference (W := W₀) le_rfl

end
end OwfCommit.V19EndLiftProofSource
