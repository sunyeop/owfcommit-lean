import OwfCommit.Recording.Roots.CommonRootReach
import OwfCommit.Recording.HeavySources.OperationalRecorder

/-! Discharge the operational recorder's reached word law from its source branch
matrices and the common root bank capacity. -/
namespace OwfCommit.CommonRootReadout

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution PublicHashKey RetainedWorkspace HeavyWorkspaceSender
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder
open private OwfCommit.HeavyPublicRecorder.trialPred OwfCommit.HeavyPublicRecorder.stopPred
  from OwfCommit.Recording.HeavySources.PublicRecorder
open private OwfCommit.RootCoverage.cut from OwfCommit.Recording.Roots.RootCoverage

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)

variable (normal : (A I f).normal n = true) (L : InstrumentReflection.Implementation C) (sign : Bool)
  (slots rootRef : ℕ) [NeZero slots] (rootReference : Fin rootRef)

local notation "positive" => (OwfCommit.PublicModel.positive I f normal)
abbrev Mode := Option (CommonPhysicalRoot.Context I f C n)
local notation "N₀" => (CommonPhysicalRoot.nativeFamily I f C n normal L sign positive)
local notation "J₀" => (HeavyCommonWorkspace.atPrefix N₀ none)
local notation "C₁" => (retainedCircuit C J₀ slots rootRef rootReference)
local notation "M₁" => (retainedLayout J₀ slots rootRef)
local notation "O₁" => (Layout.product C.output (retainedCount J₀ slots rootRef))
local notation "B₁" => (retainedBlank J₀ slots rootRef rootReference)
local notation "L₁" => (HeavyWorkspaceReflection.implementation C M₁ O₁ B₁ L)

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : Mode I f C n → Instrument Ω C.memory)
  (estimate : Mode I f C n → Ω → Instrument E C.memory)
  (repair : Mode I f C n → Ω → E →
    Operator (CommonPhysicalRoot.Bank (CommonPhysicalRoot.nativeFamily I f C n normal L sign (OwfCommit.PublicModel.positive I f normal)) none slots rootRef) →
    Instrument Unit (CommonPhysicalRoot.Working (CommonPhysicalRoot.nativeFamily I f C n normal L sign (OwfCommit.PublicModel.positive I f normal)) none))

local notation "sel" => (CommonPhysicalRoot.select I f C n)
local notation "P₀" => (CommonPhysicalRoot.factory I f C n normal L sign positive slots rootRef
  (fun i t m c => prepare (sel i t m c)) (fun i t m c => estimate (sel i t m c)) (fun i t m c => repair (sel i t m c)))

variable (blank : Fin (CommonPhysicalRoot.Bank (CommonPhysicalRoot.nativeFamily I f C n normal L sign
  (OwfCommit.PublicModel.positive I f normal)) none slots rootRef))
  (accuracy b estimates ref : ℕ) (reference : Fin ref)

local notation "W₀" => (OwfCommit.HeavyPublicRecorder.trialPred I f n accuracy + 1)
local notation "T₀" => (OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "bank" => (HeavyBankSize.capacity I f n T₀)
local notation "S₀" => (OwfCommit.HeavyOperationalRecorder.anchor I f C₁ n normal L₁ sign P₀ blank accuracy)
local notation "C₂" => (retainedCircuit C₁ S₀ bank ref reference)
local notation "M₂" => (retainedLayout S₀ bank ref)
local notation "O₂" => (Layout.product (Circuit.output C₁) (retainedCount S₀ bank ref))
local notation "B₂" => (retainedBlank S₀ bank ref reference)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
/-- The operational recorder reads the native word law at the reduced posterior of
each actual reached stop. Source locality applies to the recorded branch matrices. -/
theorem reachedRootLaw (est : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) (Circuit.memory C₁))
    (rep : HeavyOperationalRecorder.SourceRepair I f C₁ n normal L₁ sign P₀ blank accuracy b estimates)
    (locality : CommonRootReach.SourceLocal I f C n J₀ slots rootRef S₀ bank ref
      (NativeCoverage.physicalOps I f C₂ n
        (HeavyCyclicOperations.operations I f C₁ n normal P₀ positive L₁ sign blank W₀
          b bank ref reference est rep)))
    (capacity : (A I f).copies.count n * W₀ ≤ slots) :
    HeavyOperationalRecorder.ReachedRootLaw I f C₁ n normal L₁ sign P₀ blank accuracy b estimates ref reference est rep := by
  intro c j
  dsimp only
  intro m hm z hz
  let i := MarkedDecomposition.componentCopies (A I f) n c j
  let used := CommonRootReachInduct.usedBefore
    (CommonRootReachInduct.rootCost I f n c W₀) (OwfCommit.RootCoverage.cut I f n i)
  have ready := CommonRootReach.common_preRoot_window I f C n normal N₀ none slots rootRef rootReference
    S₀ bank ref reference sel prepare estimate repair _ _ c locality i hm
  have fits : used + W₀ ≤ slots := (CommonRootReachInduct.root_capacity I f n c W₀ i).trans capacity
  have wideMask := CommonPhysicalRoot.preRoot_mem I f C₂ n normal _ _ _ c i hm
  have reached := (CommonPhysicalRoot.masks_lift C₁ M₂ O₂ B₂ (A I f) n (ExchangeGrammar.rule I.wire f)
    (OwfCommit.RootCoverage.cut I f n i)) ▸ wideMask
  have reachedBase := (CommonPhysicalRoot.masks_lift C M₁ O₁ B₁ (A I f) n (ExchangeGrammar.rule I.wire f)
    (OwfCommit.RootCoverage.cut I f n i)) ▸ reached
  have innerStop := CommonRootReachBanks.lifted_stop_support S₀ bank ref (P₀ i m.transcript m.packet m.control)
    W₀ m.state hz
  exact CommonPhysicalRoot.factory_stopped_native_law I f C n normal L sign positive slots rootRef rootReference
    (fun i t m c => prepare (sel i t m c)) (fun i t m c => estimate (sel i t m c))
    (fun i t m c => repair (sel i t m c)) i m.transcript m.packet m.control reachedBase W₀ used fits
    ((M₂).reducedState m.state) innerStop ready

/-- The common inner physical root callback, indexed by the current public context. -/
abbrev factory : Copy I f n → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) (Circuit.memory C₁) := P₀

/-- The sender reflection with the common root bank retained. -/
abbrev reflection : InstrumentReflection.Implementation C₁ := L₁

end
end OwfCommit.CommonRootReadout
