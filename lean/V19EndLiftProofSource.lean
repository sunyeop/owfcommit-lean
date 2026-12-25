import V19EndLiftProofSourceTrial
import V19EndLiftProofSourceStop

/-! The exact source trial of the scheduled recorder factors through the
original sender data on each control, including the fallback to abort. -/
namespace OwfCommit.V19EndLiftProofSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open V19HeavyWorkspaceSender V19GaugeProof.Bank V19PublicKey V19MotionProof
open V19FlowProofPlan V19FreshProofDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision
  V19MotionProof.ipull RecorderInstrument.Plan.liveStopped lower Factors
  V19HeavySharedRecorder.instrument trial root

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyPublicRecorder.trialPred from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "W₀" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n a + 1)
local notation "sender" => ((G.setup b).sender)
local notation "Copy" => Fin ((S).copies.count n)
local notation "valid" => OwfCommit.V19PublicModel.positive I f h

local instance : Fintype (sender).Outcome := (sender).finiteOutcome
local instance : Fintype (sender).Estimate := (sender).finiteEstimate

abbrev source (i : Copy) (t : Transcript) (c : G.circuit.Control) :=
  trial I f G.circuit n h G.reflects sign valid ((bank G).coordinates G.blank).1 (root G b i) i t c

abbrev retained (i : Copy) (t : Transcript) (c : G.circuit.Control) :=
  V19HeavySharedRecorder.instrument I f (sender).circuit n h (sender).factory valid
    (sender).reflects sign (sender).blank W₀ i t c

theorem installed (i : Copy) (t : Transcript) (c : G.circuit.Control) :
    Factors (bank G) (source G b i t c) (retained G b i t c) :=
  shared I f G.circuit (bank G) (output G) (zero G) n h G.reflects sign valid
    i (sender).factory G.blank W₀ (root G b i) t c (root_factor G b i)

theorem reached (i : Copy) (t : Transcript) (c : G.circuit.Control)
    (p : (t,c) ∈ V19HeavyPrefixWorkspace.tree G.circuit S n (V19Abort.rule I.wire f)
      (V19FreshParent.sourceCut I.wire f n h i)) :
    Factors (bank G)
      (native I f G.circuit n h G.reflects sign valid ((bank G).coordinates G.blank).1 (root G b i) i t c)
      (retained G b i t c) := by
  have h := installed G b i t c
  unfold source trial at h
  rw [ite_eq_left (V19FiniteProofPadding.mem_source (n := n) p)] at h
  exact h

end
end OwfCommit.V19EndLiftProofSource
