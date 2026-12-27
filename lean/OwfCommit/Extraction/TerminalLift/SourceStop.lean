import OwfCommit.Extraction.TerminalLift.SourceCut
import OwfCommit.Recording.RootCircuit.Scheduled

/-! The root callback on the scheduled retained workspace induces a
finite instrument on the original sender, also for non-reached controls. -/
namespace OwfCommit.TerminalLiftSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open HeavyWorkspaceSender TrialSubspace.Bank PublicHashKey RepairOperation
open MeasuredProgramPlan RootCircuitDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
  PublicModelSchedule.trials FiniteGateCompiler.precision
  RepairOperation.ipull RecorderInstrument.Plan.liveStopped lower Factors

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "W₀" => (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Copy" => Fin ((S).copies.count n)


abbrev bank := retainedLayout (G.trial none) W₀ G.rootRef
abbrev output := Layout.product G.circuit.output (retainedCount (G.trial none) W₀ G.rootRef)
abbrev zero := retainedBlank (G.trial none) W₀ G.rootRef G.rootReference
abbrev stopped (i : Copy) (t : Transcript) (m : Message) (c : G.circuit.Control) :=
  (RootCircuitScheduled.installedRoot G b i t m c).liveStopped W₀

def root (i : Copy) (t : Transcript) (m : Message) (c : G.circuit.Control) :=
  lower (bank G) (zero G) (stopped G b i t m c)

theorem root_factor (i : Copy) (t : Transcript) (m : Message) (c : G.circuit.Control) :
    Factors (bank G) (root G b i t m c) (stopped G b i t m c) := by
  unfold root stopped
  rw [RootCircuitScheduled.installedRoot_eq G b i t m c]
  exact stop (G.trial (CommonPhysicalRoot.select I f G.circuit n i t m c)) W₀ G.rootRef
    (G.estimate b (CommonPhysicalRoot.select I f G.circuit n i t m c)) (G.raw b)
    (PublicRepairSchedule.η (G.precision b)/2) (G.precision b) G.rootReference (W := W₀) le_rfl

end
end OwfCommit.TerminalLiftSource
