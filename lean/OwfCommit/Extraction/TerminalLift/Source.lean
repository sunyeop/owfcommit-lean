import OwfCommit.Extraction.TerminalLift.SourceTrial
import OwfCommit.Extraction.TerminalLift.SourceStop

/-! The exact source trial of the scheduled recorder factors through the
original sender data on each control, including the fallback to abort. -/
namespace OwfCommit.TerminalLiftSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open HeavyWorkspaceSender TrialSubspace.Bank PublicHashKey RepairOperation
open MeasuredProgramPlan RootCircuitDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
  PublicModelSchedule.trials FiniteGateCompiler.precision
  RepairOperation.ipull RecorderInstrument.Plan.liveStopped lower Factors
  HeavySharedRecorder.instrument trial root

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "W₀" => (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1)
local notation "sender" => ((G.setup b).sender)
local notation "Copy" => Fin ((S).copies.count n)
local notation "valid" => OwfCommit.PublicModel.positive I f h

local instance : Fintype (sender).Outcome := (sender).finiteOutcome
local instance : Fintype (sender).Estimate := (sender).finiteEstimate

abbrev source (i : Copy) (t : Transcript) (c : G.circuit.Control) :=
  trial I f G.circuit n h G.reflects sign valid ((bank G).coordinates G.blank).1 (root G b i) i t c

abbrev retained (i : Copy) (t : Transcript) (c : G.circuit.Control) :=
  HeavySharedRecorder.instrument I f (sender).circuit n h (sender).factory valid
    (sender).reflects sign (sender).blank W₀ i t c

theorem installed (i : Copy) (t : Transcript) (c : G.circuit.Control) :
    Factors (bank G) (source G b i t c) (retained G b i t c) :=
  shared I f G.circuit (bank G) (output G) (zero G) n h G.reflects sign valid
    i (sender).factory G.blank W₀ (root G b i) t c (root_factor G b i)

theorem reached (i : Copy) (t : Transcript) (c : G.circuit.Control)
    (p : (t,c) ∈ HeavyPrefixWorkspace.tree G.circuit S n (ExchangeGrammar.rule I.wire f)
      (FreshParent.sourceCut I.wire f n h i)) :
    Factors (bank G)
      (native I f G.circuit n h G.reflects sign valid ((bank G).coordinates G.blank).1 (root G b i) i t c)
      (retained G b i t c) := by
  have h := installed G b i t c
  unfold source trial at h
  rw [ite_eq_left (ControllerBoundPadding.mem_source (n := n) p)] at h
  exact h

end
end OwfCommit.TerminalLiftSource
