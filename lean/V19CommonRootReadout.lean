import V19CommonRootReach
import V19HeavyOperationalRecorder

/-! Discharge the operational recorder's reached word law from its source branch
matrices and the common root bank capacity. -/
namespace OwfCommit.V19CommonRootReadout

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution V19PublicKey V19RetainedWorkspace V19HeavyWorkspaceSender
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyOperationalRecorder.anchor from V19HeavyOperationalRecorder
open private OwfCommit.V19HeavyPublicRecorder.trialPred OwfCommit.V19HeavyPublicRecorder.stopPred
  from V19HeavyPublicRecorder
open private OwfCommit.V19RootCoverage.cut from V19RootCoverage

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)

variable (normal : (A I f).normal n = true) (L : V19InstrumentReflection.Implementation C) (sign : Bool)
  (slots rootRef : ℕ) [NeZero slots] (rootReference : Fin rootRef)

local notation "positive" => (OwfCommit.V19PublicModel.positive I f normal)
abbrev Mode := Option (V19CommonPhysicalRoot.Context I f C n)
local notation "N₀" => (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign positive)
local notation "J₀" => (V19HeavyCommonWorkspace.atPrefix N₀ none)
local notation "C₁" => (retainedCircuit C J₀ slots rootRef rootReference)
local notation "M₁" => (retainedLayout J₀ slots rootRef)
local notation "O₁" => (Layout.product C.output (retainedCount J₀ slots rootRef))
local notation "B₁" => (retainedBlank J₀ slots rootRef rootReference)
local notation "L₁" => (V19HeavyWorkspaceReflection.implementation C M₁ O₁ B₁ L)

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : Mode I f C n → Instrument Ω C.memory)
  (estimate : Mode I f C n → Ω → Instrument E C.memory)
  (repair : Mode I f C n → Ω → E →
    Operator (V19CommonPhysicalRoot.Bank (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign (OwfCommit.V19PublicModel.positive I f normal)) none slots rootRef) →
    Instrument Unit (V19CommonPhysicalRoot.Working (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign (OwfCommit.V19PublicModel.positive I f normal)) none))

local notation "sel" => (V19CommonPhysicalRoot.select I f C n)
local notation "P₀" => (V19CommonPhysicalRoot.factory I f C n normal L sign positive slots rootRef
  (fun i t m c => prepare (sel i t m c)) (fun i t m c => estimate (sel i t m c)) (fun i t m c => repair (sel i t m c)))

variable (blank : Fin (V19CommonPhysicalRoot.Bank (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
  (OwfCommit.V19PublicModel.positive I f normal)) none slots rootRef))
  (accuracy b estimates ref : ℕ) (reference : Fin ref)

local notation "W₀" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n accuracy + 1)
local notation "T₀" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "bank" => (V19HeavyBankSize.capacity I f n T₀)
local notation "S₀" => (OwfCommit.V19HeavyOperationalRecorder.anchor I f C₁ n normal L₁ sign P₀ blank accuracy)
local notation "C₂" => (retainedCircuit C₁ S₀ bank ref reference)
local notation "M₂" => (retainedLayout S₀ bank ref)
local notation "O₂" => (Layout.product (Circuit.output C₁) (retainedCount S₀ bank ref))
local notation "B₂" => (retainedBlank S₀ bank ref reference)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
/-- The operational recorder reads the native word law at the reduced posterior of
each actual reached stop. Source locality applies to the recorded branch matrices. -/
theorem reachedRootLaw (est : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) (Circuit.memory C₁))
    (rep : V19HeavyOperationalRecorder.SourceRepair I f C₁ n normal L₁ sign P₀ blank accuracy b estimates)
    (locality : V19CommonRootReach.SourceLocal I f C n J₀ slots rootRef S₀ bank ref
      (V19NativeCoverage.physicalOps I f C₂ n
        (V19HeavyCyclicOperations.operations I f C₁ n normal P₀ positive L₁ sign blank W₀
          b bank ref reference est rep)))
    (capacity : (A I f).copies.count n * W₀ ≤ slots) :
    V19HeavyOperationalRecorder.ReachedRootLaw I f C₁ n normal L₁ sign P₀ blank accuracy b estimates ref reference est rep := by
  intro c j
  dsimp only
  intro m hm z hz
  let i := V19MarkedDecomposition.componentCopies (A I f) n c j
  let used := V19CommonRootReachInduct.usedBefore
    (V19CommonRootReachInduct.rootCost I f n c W₀) (OwfCommit.V19RootCoverage.cut I f n i)
  have ready := V19CommonRootReach.common_preRoot_window I f C n normal N₀ none slots rootRef rootReference
    S₀ bank ref reference sel prepare estimate repair _ _ c locality i hm
  have fits : used + W₀ ≤ slots := (V19CommonRootReachInduct.root_capacity I f n c W₀ i).trans capacity
  have wideMask := V19CommonPhysicalRoot.preRoot_mem I f C₂ n normal _ _ _ c i hm
  have reached := (V19CommonPhysicalRoot.masks_lift C₁ M₂ O₂ B₂ (A I f) n (V19Abort.rule I.wire f)
    (OwfCommit.V19RootCoverage.cut I f n i)) ▸ wideMask
  have reachedBase := (V19CommonPhysicalRoot.masks_lift C M₁ O₁ B₁ (A I f) n (V19Abort.rule I.wire f)
    (OwfCommit.V19RootCoverage.cut I f n i)) ▸ reached
  have innerStop := V19CommonRootReachBanks.lifted_stop_support S₀ bank ref (P₀ i m.transcript m.packet m.control)
    W₀ m.state hz
  exact V19CommonPhysicalRoot.factory_stopped_native_law I f C n normal L sign positive slots rootRef rootReference
    (fun i t m c => prepare (sel i t m c)) (fun i t m c => estimate (sel i t m c))
    (fun i t m c => repair (sel i t m c)) i m.transcript m.packet m.control reachedBase W₀ used fits
    ((M₂).reducedState m.state) innerStop ready

/-- The common inner physical root callback, indexed by the current public context. -/
abbrev factory : Copy I f n → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) (Circuit.memory C₁) := P₀

/-- The sender reflection with the common root bank retained. -/
abbrev reflection : V19InstrumentReflection.Implementation C₁ := L₁

end
end OwfCommit.V19CommonRootReadout
