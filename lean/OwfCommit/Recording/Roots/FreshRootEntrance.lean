import OwfCommit.Recording.Roots.FreshRootReadout
import OwfCommit.Recording.Roots.RootWindowTransport
import OwfCommit.Binding.Reduction.PublicRepairSchedule

/-! The fresh-bank root entrance preserves the native guessing score when
the small sender's preparation preserves its memory after erasing the label. -/
namespace OwfCommit.FreshRootEntrance

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument SourceRootReadout
open PublicHashKey RetainedWorkspace HeavyWorkspaceSender CompilerTarget InstrumentComposition
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder
open private OwfCommit.HeavyPublicRecorder.stopPred from OwfCommit.Recording.HeavySources.PublicRecorder

section Preparation

/-- A classical random label can be chosen privately without changing the
unconditional sender state. -/
theorem sample_preserves {Ω : Type} [Fintype Ω] {m : ℕ} (μ : PMF Ω) (ρ : Operator m) :
    (∑ ω, branchOperator (sample μ m) ω ρ) = ρ := by
  have branch (ω : Ω) : branchOperator (sample μ m) ω ρ = (μ ω).toReal • ρ := by
    have h := sample_branch μ ω (unitReference ρ)
    rw [unitReference_branch] at h
    ext a b : 1
    exact congrArg (fun M : JointOperator m 1 => M (a,0) (b,0)) h
  have total : (∑ ω, (μ ω).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top μ ω),
      ← tsum_fintype (L := SummationFilter.unconditional Ω), μ.tsum_coe, ENNReal.toReal_one]
  simp only [branch, ← Finset.sum_smul, total, one_smul]

end Preparation

private theorem common_prepare_gate {P Y Ω E : Type} [Fintype P] [Fintype Y] [Fintype Ω] [Fintype E]
    {m : ℕ} (family : P → Instrument (Option Y) m) (anchor chosen : P)
    (slots ref : ℕ) [NeZero slots] (prepare : Instrument Ω m) (estimate : Ω → Instrument E m)
    (repair : Ω → E → Operator (CommonPhysicalRoot.Bank family anchor slots ref) →
      Instrument Unit (CommonPhysicalRoot.Working family anchor)) :
    (FreshRootStopped.fresh (HeavyCommonWorkspace.atPrefix family chosen) slots ref
      (CommonPhysicalRoot.plan family anchor slots ref prepare estimate repair chosen)).root =
      RootBankReset.afterRoot (HeavyCommonWorkspace.atPrefix family anchor) slots ref
        (instrument (retainedLayout (HeavyCommonWorkspace.atPrefix family anchor) slots ref) prepare) := rfl

private theorem prepare_marginal {Ω : Type} [Fintype Ω] {m w : ℕ} (memory : Layout m w)
    (P : Instrument Ω m) (ρ : Operator memory.dim)
    (preserves : (∑ ω, branchOperator P ω (memory.reduce ρ)) = memory.reduce ρ) :
    memory.reduce (∑ ω, branchOperator (instrument memory P) ω ρ) = memory.reduce ρ := by
  rw [Layout.reduce_sum]
  exact (Finset.sum_congr rfl (fun ω _ => reduce_branch memory P ω ρ)).trans preserves

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)

variable (normal : (A I f).normal n = true) (L : InstrumentReflection.Implementation C) (sign : Bool)
  (slots rootRef : ℕ) [NeZero slots] (rootReference : Fin rootRef)

local notation "positive" => (OwfCommit.PublicModel.positive I f normal)
local notation "N₀" => (CommonPhysicalRoot.nativeFamily I f C n normal L sign positive)
local notation "J₀" => (HeavyCommonWorkspace.atPrefix N₀ none)
local notation "C₁" => (retainedCircuit C J₀ slots rootRef rootReference)
local notation "M₁" => (retainedLayout J₀ slots rootRef)
local notation "L₁" => (CommonRootReadout.reflection I f C n normal L sign slots rootRef rootReference)

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : CommonRootReadout.Mode I f C n → Instrument Ω C.memory)
  (estimate : CommonRootReadout.Mode I f C n → Ω → Instrument E C.memory)
  (repair : CommonRootReadout.Mode I f C n → Ω → E →
    Operator (CommonPhysicalRoot.Bank (CommonPhysicalRoot.nativeFamily I f C n normal L sign
      (OwfCommit.PublicModel.positive I f normal)) none slots rootRef) →
    Instrument Unit (CommonPhysicalRoot.Working (CommonPhysicalRoot.nativeFamily I f C n normal L sign
      (OwfCommit.PublicModel.positive I f normal)) none))

local notation "P₀" => (FreshRootReadout.factory I f C n normal L sign slots rootRef rootReference
  prepare estimate repair)

variable (blank : Fin (CommonPhysicalRoot.Bank (CommonPhysicalRoot.nativeFamily I f C n normal L sign
  (OwfCommit.PublicModel.positive I f normal)) none slots rootRef))
  (accuracy b estimates ref : ℕ) (reference : Fin ref)

local notation "T₀" => (OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "bank" => (HeavyBankSize.capacity I f n T₀)
local notation "S₀" => (OwfCommit.HeavyOperationalRecorder.anchor I f C₁ n normal L₁ sign P₀ blank accuracy)
local notation "M₂" => (retainedLayout S₀ bank ref)
local notation "O₂" => (Layout.product (Circuit.output C₁) (retainedCount S₀ bank ref))
local notation "B₂" => (retainedBlank S₀ bank ref reference)

private abbrev EstimateFamily := Copy I f n → Transcript → C.Control →
  Instrument (Option (Fin estimates)) (Circuit.memory C₁)

private abbrev RepairFamily :=
  HeavyOperationalRecorder.SourceRepair I f C₁ n normal L₁ sign P₀ blank accuracy b estimates

variable (est : EstimateFamily I f C n normal L sign slots rootRef rootReference estimates)
  (rep : RepairFamily I f C n normal L sign slots rootRef rootReference prepare estimate repair blank accuracy b estimates)

local notation "Q" => (HeavyOperationalRecorder.recorder I f C₁ n normal L₁ sign P₀ blank accuracy b estimates
  ref reference est rep)

private theorem prepare_gate (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) :
    (P₀ i t mask ctrl).root = RootBankReset.afterRoot J₀ slots rootRef
      (instrument M₁ (prepare (CommonPhysicalRoot.select I f C n i t mask ctrl))) := by
  let chosen := CommonPhysicalRoot.select I f C n i t mask ctrl
  exact common_prepare_gate N₀ none chosen slots rootRef (prepare chosen) (estimate chosen) (repair chosen)

private theorem outer_root (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (raw : RawSource.Raw (Q).T (Q).padded estimates (2^TreeSourceExtraction.fingerprintBits (d n) b)
      (ProtectedMiss.indicesAt n) (2^b)) :
    ((Q).base i t mask ctrl raw).root = instrument M₂ (RootBankReset.afterRoot J₀ slots rootRef
      (instrument M₁ (prepare (CommonPhysicalRoot.select I f C n i t mask ctrl)))) := by
  change instrument M₂ (P₀ i t mask ctrl).root = _
  exact congrArg (instrument M₂) (prepare_gate I f C n normal L sign slots rootRef rootReference
    prepare estimate repair i t mask ctrl)

set_option maxHeartbeats 800000 in
/-- The actual fresh-root recorder preserves the scored sender marginal at
its entrance. Neither quantum bank is assumed uncorrelated with the sender. -/
theorem entrance (preparation_preserves : ∀ mode (ρ : Operator C.memory),
    (∑ ω, branchOperator (prepare mode) ω ρ) = ρ) : PublicRepairSchedule.RootEntrancePreserves Q := by
  intro comp j m _
  dsimp only
  let i := MarkedDecomposition.componentCopies (A I f) n comp j
  let mode := CommonPhysicalRoot.select I f C n i m.transcript m.packet m.control
  let P := instrument M₁ (prepare mode)
  have preserved : (M₁).reduce (∑ ω, branchOperator P ω ((M₂).reduce m.state.density)) =
      (M₁).reduce ((M₂).reduce m.state.density) :=
    prepare_marginal M₁ (prepare mode) ((M₂).reduce m.state.density) (preparation_preserves mode _)
  let raw := RawSource.erase (m.memory.sources i)
  let effect := GuessEffect.binaryEffect (C := (Q).circuit) I f n (ExchangeGrammar.rule I.wire f) sign normal comp i
    m.transcript m.packet m.control
  change OpeningHybrid.born effect (∑ ω, branchOperator ((Q).base i m.transcript m.packet m.control raw).root
    ω m.state.density) = OpeningHybrid.born effect m.state.density
  have gate := outer_root I f C n normal L sign slots rootRef rootReference prepare estimate repair blank accuracy b
    estimates ref reference est rep i m.transcript m.packet m.control raw
  have score := RootWindowTransport.afterRoot_native_checkpoint I f C J₀ slots rootRef rootReference
    n normal comp i sign m.transcript m.packet m.control M₂ O₂ B₂ P m.state preserved
  refine (congrArg (fun gate => OpeningHybrid.born effect (∑ ω, branchOperator gate ω m.state.density)) gate).trans ?_
  exact score

end
end OwfCommit.FreshRootEntrance
