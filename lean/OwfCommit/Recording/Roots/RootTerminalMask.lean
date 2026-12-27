import OwfCommit.Recording.Roots.RootScheduledSetup
import OwfCommit.Recording.Roots.FreshRootPrefix

/-! The scheduled terminal estimate is evaluated on the actual reached mask
and on each unnormalized positive prefix of its physical root program. -/
namespace OwfCommit.RootTerminalMask

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open PublicHashKey RetainedWorkspace HeavyWorkspaceSender
open scoped Classical ComplexOrder
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option backward.isDefEq.lazyWhnfCore false

open private OwfCommit.FreshRootSetup.slots OwfCommit.FreshRootSetup.native from OwfCommit.Recording.Roots.FreshRootSetup
open private OwfCommit.FreshRootPrefix.Mask from OwfCommit.Recording.Roots.FreshRootPrefix
open private OwfCommit.PublicRepairSchedule.maskLaw OwfCommit.PublicRepairSchedule.root
  OwfCommit.PublicRepairSchedule.physical OwfCommit.PublicRepairSchedule.savedInitial from OwfCommit.Binding.Reduction.PublicRepairSchedule
open private OwfCommit.RootRepairBound.atMask from OwfCommit.Recording.Roots.RootRepairBound
open private OwfCommit.RootCoverage.cut OwfCommit.RootCoverage.Mask from OwfCommit.Recording.Roots.RootCoverage
open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder

private theorem common_estimate_gate {P Y Ω E : Type} [Fintype P] [Fintype Y] [Fintype Ω] [Fintype E]
    {m : ℕ} (family : P → Instrument (Option Y) m) (base chosen : P)
    (slots ref : ℕ) [NeZero slots] (prepare : Instrument Ω m) (estimate : Ω → Instrument E m)
    (repair : Ω → E → Operator (CommonPhysicalRoot.Bank family base slots ref) →
      Instrument Unit (CommonPhysicalRoot.Working family base)) (ω : Ω) :
    (FreshRootStopped.fresh (HeavyCommonWorkspace.atPrefix family chosen) slots ref
      (CommonPhysicalRoot.plan family base slots ref prepare estimate repair chosen)).estimate ω =
    instrument (retainedLayout (HeavyCommonWorkspace.atPrefix family base) slots ref) (estimate ω) := rfl

attribute [local irreducible] ProtocolGrid.schedule CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
set_option allowUnsafeReducibility true in
attribute [local reducible] RootScheduledSetup.Parameters.setup FreshRootSetup.Setup.sender
  FiniteGateCompiler.Sender.install OperationalSourceEstimate.Input.native
  HeavyOperationalRecorder.recorder HeavySharedRecorder.circuit retainedCircuit circuit

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign k) (b : ℕ)

private abbrev A (I : Index F) (f : FunctionFamily d) := ProtocolGrid.schedule I.wire f
local notation "U" => (G.setup b)
local notation "X" => (U).input b
private abbrev recorder : PublicModel.Recorder I f n h sign := (X).native.recorder
local notation "Q" => (recorder G b)
local notation "N" => (PublicRepairSchedule.nativeCutoff Q k)
local notation "C₀" => (U).circuit
local notation "S₀" => (OwfCommit.FreshRootSetup.slots I f n k)
local notation "N₀" => (OwfCommit.FreshRootSetup.native I f n h sign C₀ G.reflects)
local notation "J₀" => (HeavyCommonWorkspace.atPrefix N₀ none)
local notation "L₁" => (retainedLayout J₀ S₀ G.rootRef)
local notation "O₁" => (Layout.product (Circuit.output C₀) (retainedCount J₀ S₀ G.rootRef))
local notation "B₁" => (retainedBlank J₀ S₀ G.rootRef G.rootReference)
local notation "C₁" => (retainedCircuit C₀ J₀ S₀ G.rootRef G.rootReference)
local notation "J₁" => (OwfCommit.HeavyOperationalRecorder.anchor I f C₁ n h (X).reflects sign (X).factory (X).blank k)
local notation "S₁" => (HeavyBankSize.capacity I f n (Q).T)
local notation "L₂" => (retainedLayout J₁ S₁ G.sourceRef)
local notation "O₂" => (Layout.product (Circuit.output C₁) (retainedCount J₁ S₁ G.sourceRef))
local notation "B₂" => (retainedBlank J₁ S₁ G.sourceRef G.sourceReference)
local notation "C₂" => (Q).circuit

variable (c : Fin ((A I f).componentsPred n + 1)) (j : Fin ((A I f).repetitionsPred n + 1))
local notation "i" => (MarkedDecomposition.componentCopies (A I f) n c j)
local notation "P" => (OwfCommit.PublicRepairSchedule.root Q)

private abbrev Mask := OwfCommit.RootCoverage.Mask I f C₂ n (W := (Q).W) (T := (Q).T)
  (sites := ProtectedMiss.sitesAt I f n) (padded := (Q).padded) (estimates := (Q).estimates)
  (seeds := 2^TreeSourceExtraction.fingerprintBits (d n) (Q).b)
  (indices := ProtectedMiss.indicesAt n) (fingerprints := 2^(Q).b)

variable (m : Mask G b)
set_option maxHeartbeats 500000 in
private abbrev transcript : Transcript := m.transcript
set_option maxHeartbeats 500000 in
private abbrev packet : Message := m.packet
set_option maxHeartbeats 500000 in
private abbrev control : (C₀).Control := m.control

local notation "tₘ" => (transcript G b m)
local notation "pₘ" => (packet G b m)
local notation "cₘ" => (control G b m)
local notation "Pₘ" => (OwfCommit.RootRepairBound.atMask I f C₂ n P i m)
local notation "ω₀" => (GuessEffect.guessingInstrument (C := C₂) I f n (ExchangeGrammar.rule I.wire f)
  sign h c i tₘ pₘ cₘ)
set_option maxHeartbeats 500000 in
private def maskLaw : PMF (Option (Mask G b)) :=
  OwfCommit.PublicRepairSchedule.maskLaw Q c j

local notation "reached" => (some m ∈ (maskLaw G b c j).support)
local notation "mode" => (CommonPhysicalRoot.select I f C₀ n i tₘ pₘ cₘ)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1500 in
private theorem installed_estimate (ω : Unit) :
    (Pₘ).estimate ω = instrument L₂ (instrument L₁ (G.estimate b mode ω)) := by
  change instrument L₂ (((X).factory i tₘ pₘ cₘ).estimate ω) = _
  exact congrArg (instrument L₂) (common_estimate_gate N₀ none mode S₀ G.rootRef
    ((U).prepare mode) (G.estimate b mode) ((U).repair mode) ω)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1500 in
/-- The original sender's selector sees the same live public root context as
the two retained sender layers. -/
theorem selected_mask (seen : reached) :
    (tₘ,pₘ,cₘ) ∈ CommonPhysicalRoot.masks C₀ (A I f) n
      (ExchangeGrammar.rule I.wire f) (OwfCommit.RootCoverage.cut I f n i) := by
  have wide := CommonPhysicalRoot.preRoot_mem I f C₂ n h
    (OwfCommit.PublicRepairSchedule.physical Q) (OwfCommit.PublicRepairSchedule.savedInitial Q) P c i seen
  exact RootTerminalEstimate.selected_context I f C₀ n i tₘ pₘ cₘ
    L₁ O₁ B₁ L₂ O₂ B₂ wide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1500 in
/-- Terminal loss of the actual native guessing score on an arbitrary
positive block at a reached mask. Both physical workspace banks are retained. -/
theorem terminal (analysis : FiniteGateCompiler.RepeatBound)
    (seen : reached)
    (ω : Unit) (ρ : JointOperator (C₂).memory 1) (hp : ρ.PosSemidef) :
    RecorderRepairCost.success ω₀ ρ -
      ∑ e : RootTerminalEstimate.Label (G.precision b),
        RecorderRepairCost.success ω₀ (((Pₘ).estimate ω).branch e ρ) ≤
      PublicRepairSchedule.terminal N * ρ.trace.re := by
  have wide := CommonPhysicalRoot.preRoot_mem I f C₂ n h
    (OwfCommit.PublicRepairSchedule.physical Q) (OwfCommit.PublicRepairSchedule.savedInitial Q) P c i seen
  have installed := installed_estimate G b c j m ω
  have bound := RootTerminalEstimate.component_terminal I f C₀ n h sign tₘ pₘ cₘ
    L₁ O₁ B₁ L₂ O₂ B₂ c j (G.precision b) analysis (G.positive b) wide
    ((Pₘ).estimate ω) installed ρ hp
  simpa only [G.cutoff b] using bound

local notation "Rₘ" => (RootRepairBound.nativeProgram I f C₂ n h P c i sign m
  (FreshRootPrefix.wiring U b c j m))
local notation "checkpoint" => (RootRepairBound.checkpoint m.state)
local notation "onePlan" => (fun _ : Unit => Pₘ)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1500 in
/-- The terminal field of the repair certificate, evaluated on the original
prefix blocks of the scheduled root program. -/
theorem prefix_estimate (analysis : FiniteGateCompiler.RepeatBound) (seen : reached)
    (s : Fin (Q).W) (t : Fin 1) (u ω : Unit)
    (history : History (RootTerminalEstimate.Label (G.precision b)) (Bits (F.width n)) s.val) :
    let ρ := RecorderRepairCost.prefixBlock checkpoint onePlan s.val t u ω history
    0 < ρ.trace.re →
      RecorderRepairCost.success ((Rₘ).guess u ω) ρ -
        ∑ e : RootTerminalEstimate.Label (G.precision b),
          RecorderRepairCost.success ((Rₘ).guess u ω) (((Pₘ).estimate ω).branch e ρ) ≤
        PublicRepairSchedule.terminal N * ρ.trace.re := by
  let ρ := RecorderRepairCost.prefixBlock checkpoint onePlan s.val t u ω history
  have hp : ρ.PosSemidef :=
    ((Pₘ).runCycles ω s.val).branch_pos history ((Pₘ).root.branch_pos ω ((checkpoint).block_pos t u))
  exact fun _ => terminal G b c j m analysis seen ω ρ hp

end
end OwfCommit.RootTerminalMask
