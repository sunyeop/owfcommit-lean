import V19FreshRootReadout
import V19RootWindowTransport
import V19PublicRepairSchedule

/-! The fresh-bank root entrance preserves the native guessing score when
the small sender's preparation preserves its memory after erasing the label. -/
namespace OwfCommit.V19FreshRootEntrance

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument SourceRootReadout
open V19PublicKey V19RetainedWorkspace V19HeavyWorkspaceSender CompilerTarget InstrumentComposition
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyOperationalRecorder.anchor from V19HeavyOperationalRecorder
open private OwfCommit.V19HeavyPublicRecorder.stopPred from V19HeavyPublicRecorder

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
    (repair : Ω → E → Operator (V19CommonPhysicalRoot.Bank family anchor slots ref) →
      Instrument Unit (V19CommonPhysicalRoot.Working family anchor)) :
    (V19FreshRootStopped.fresh (V19HeavyCommonWorkspace.atPrefix family chosen) slots ref
      (V19CommonPhysicalRoot.plan family anchor slots ref prepare estimate repair chosen)).root =
      V19RootBankReset.afterRoot (V19HeavyCommonWorkspace.atPrefix family anchor) slots ref
        (instrument (retainedLayout (V19HeavyCommonWorkspace.atPrefix family anchor) slots ref) prepare) := rfl

private theorem prepare_marginal {Ω : Type} [Fintype Ω] {m w : ℕ} (memory : Layout m w)
    (P : Instrument Ω m) (ρ : Operator memory.dim)
    (preserves : (∑ ω, branchOperator P ω (memory.reduce ρ)) = memory.reduce ρ) :
    memory.reduce (∑ ω, branchOperator (instrument memory P) ω ρ) = memory.reduce ρ := by
  rw [Layout.reduce_sum]
  exact (Finset.sum_congr rfl (fun ω _ => reduce_branch memory P ω ρ)).trans preserves

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)

variable (normal : (A I f).normal n = true) (L : V19InstrumentReflection.Implementation C) (sign : Bool)
  (slots rootRef : ℕ) [NeZero slots] (rootReference : Fin rootRef)

local notation "positive" => (OwfCommit.V19PublicModel.positive I f normal)
local notation "N₀" => (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign positive)
local notation "J₀" => (V19HeavyCommonWorkspace.atPrefix N₀ none)
local notation "C₁" => (retainedCircuit C J₀ slots rootRef rootReference)
local notation "M₁" => (retainedLayout J₀ slots rootRef)
local notation "L₁" => (V19CommonRootReadout.reflection I f C n normal L sign slots rootRef rootReference)

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : V19CommonRootReadout.Mode I f C n → Instrument Ω C.memory)
  (estimate : V19CommonRootReadout.Mode I f C n → Ω → Instrument E C.memory)
  (repair : V19CommonRootReadout.Mode I f C n → Ω → E →
    Operator (V19CommonPhysicalRoot.Bank (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
      (OwfCommit.V19PublicModel.positive I f normal)) none slots rootRef) →
    Instrument Unit (V19CommonPhysicalRoot.Working (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
      (OwfCommit.V19PublicModel.positive I f normal)) none))

local notation "P₀" => (V19FreshRootReadout.factory I f C n normal L sign slots rootRef rootReference
  prepare estimate repair)

variable (blank : Fin (V19CommonPhysicalRoot.Bank (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
  (OwfCommit.V19PublicModel.positive I f normal)) none slots rootRef))
  (accuracy b estimates ref : ℕ) (reference : Fin ref)

local notation "T₀" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "bank" => (V19HeavyBankSize.capacity I f n T₀)
local notation "S₀" => (OwfCommit.V19HeavyOperationalRecorder.anchor I f C₁ n normal L₁ sign P₀ blank accuracy)
local notation "M₂" => (retainedLayout S₀ bank ref)
local notation "O₂" => (Layout.product (Circuit.output C₁) (retainedCount S₀ bank ref))
local notation "B₂" => (retainedBlank S₀ bank ref reference)

private abbrev EstimateFamily := Copy I f n → Transcript → C.Control →
  Instrument (Option (Fin estimates)) (Circuit.memory C₁)

private abbrev RepairFamily :=
  V19HeavyOperationalRecorder.SourceRepair I f C₁ n normal L₁ sign P₀ blank accuracy b estimates

variable (est : EstimateFamily I f C n normal L sign slots rootRef rootReference estimates)
  (rep : RepairFamily I f C n normal L sign slots rootRef rootReference prepare estimate repair blank accuracy b estimates)

local notation "Q" => (V19HeavyOperationalRecorder.recorder I f C₁ n normal L₁ sign P₀ blank accuracy b estimates
  ref reference est rep)

private theorem prepare_gate (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) :
    (P₀ i t mask ctrl).root = V19RootBankReset.afterRoot J₀ slots rootRef
      (instrument M₁ (prepare (V19CommonPhysicalRoot.select I f C n i t mask ctrl))) := by
  let chosen := V19CommonPhysicalRoot.select I f C n i t mask ctrl
  exact common_prepare_gate N₀ none chosen slots rootRef (prepare chosen) (estimate chosen) (repair chosen)

private theorem outer_root (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (raw : V19RawSource.Raw (Q).T (Q).padded estimates (2^V19SourceExtraction.fingerprintBits (d n) b)
      (V19ProtectedMiss.indicesAt n) (2^b)) :
    ((Q).base i t mask ctrl raw).root = instrument M₂ (V19RootBankReset.afterRoot J₀ slots rootRef
      (instrument M₁ (prepare (V19CommonPhysicalRoot.select I f C n i t mask ctrl)))) := by
  change instrument M₂ (P₀ i t mask ctrl).root = _
  exact congrArg (instrument M₂) (prepare_gate I f C n normal L sign slots rootRef rootReference
    prepare estimate repair i t mask ctrl)

set_option maxHeartbeats 800000 in
/-- The actual fresh-root recorder preserves the scored sender marginal at
its entrance. Neither quantum bank is assumed uncorrelated with the sender. -/
theorem entrance (preparation_preserves : ∀ mode (ρ : Operator C.memory),
    (∑ ω, branchOperator (prepare mode) ω ρ) = ρ) : V19PublicRepairSchedule.RootEntrancePreserves Q := by
  intro comp j m _
  dsimp only
  let i := V19MarkedDecomposition.componentCopies (A I f) n comp j
  let mode := V19CommonPhysicalRoot.select I f C n i m.transcript m.packet m.control
  let P := instrument M₁ (prepare mode)
  have preserved : (M₁).reduce (∑ ω, branchOperator P ω ((M₂).reduce m.state.density)) =
      (M₁).reduce ((M₂).reduce m.state.density) :=
    prepare_marginal M₁ (prepare mode) ((M₂).reduce m.state.density) (preparation_preserves mode _)
  let raw := V19RawSource.erase (m.memory.sources i)
  let effect := V19GuessEffect.binaryEffect (C := (Q).circuit) I f n (V19Abort.rule I.wire f) sign normal comp i
    m.transcript m.packet m.control
  change OpeningHybrid.born effect (∑ ω, branchOperator ((Q).base i m.transcript m.packet m.control raw).root
    ω m.state.density) = OpeningHybrid.born effect m.state.density
  have gate := outer_root I f C n normal L sign slots rootRef rootReference prepare estimate repair blank accuracy b
    estimates ref reference est rep i m.transcript m.packet m.control raw
  have score := V19RootWindowTransport.afterRoot_native_checkpoint I f C J₀ slots rootRef rootReference
    n normal comp i sign m.transcript m.packet m.control M₂ O₂ B₂ P m.state preserved
  refine (congrArg (fun gate => OpeningHybrid.born effect (∑ ω, branchOperator gate ω m.state.density)) gate).trans ?_
  exact score

end
end OwfCommit.V19FreshRootEntrance
