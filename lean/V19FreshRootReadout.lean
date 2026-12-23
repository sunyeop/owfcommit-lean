import V19CommonRootReadout
import V19FreshRootStopped

/-! Private root work is initialized at each root entrance. The physical
recorder can therefore prove its reached native word law for arbitrary
incoming source posteriors on the same retained register. -/
namespace OwfCommit.V19FreshRootReadout

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution V19PublicKey V19RetainedWorkspace V19HeavyWorkspaceSender
open scoped Classical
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
private abbrev R := V19Abort.rule I.wire f

variable (normal : (A I f).normal n = true) (L : V19InstrumentReflection.Implementation C) (sign : Bool)
  (slots rootRef : ℕ) [NeZero slots] (rootReference : Fin rootRef)

local notation "positive" => (OwfCommit.V19PublicModel.positive I f normal)
local notation "N₀" => (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign positive)
local notation "J₀" => (V19HeavyCommonWorkspace.atPrefix N₀ none)
local notation "C₁" => (retainedCircuit C J₀ slots rootRef rootReference)
local notation "M₁" => (retainedLayout J₀ slots rootRef)
local notation "O₁" => (Layout.product C.output (retainedCount J₀ slots rootRef))
local notation "B₁" => (retainedBlank J₀ slots rootRef rootReference)
local notation "L₁" => (V19CommonRootReadout.reflection I f C n normal L sign slots rootRef rootReference)

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : V19CommonRootReadout.Mode I f C n → Instrument Ω C.memory)
  (estimate : V19CommonRootReadout.Mode I f C n → Ω → Instrument E C.memory)
  (repair : V19CommonRootReadout.Mode I f C n → Ω → E →
    Operator (V19CommonPhysicalRoot.Bank (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
      (OwfCommit.V19PublicModel.positive I f normal)) none slots rootRef) →
    Instrument Unit (V19CommonPhysicalRoot.Working (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
      (OwfCommit.V19PublicModel.positive I f normal)) none))

local notation "selected" => (V19CommonPhysicalRoot.select I f C n)
local notation "base" => (V19CommonRootReadout.factory I f C n normal L sign slots rootRef rootReference
  prepare estimate repair)

/-- The physical factory uses the same root trial and cycle, with a fresh
private work bank for each invocation. -/
abbrev factory (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) :
    Plan Ω E (Bits (F.width n)) (Circuit.memory C₁) :=
  V19FreshRootStopped.fresh (V19HeavyCommonWorkspace.atPrefix N₀ (selected i t mask ctrl))
    slots rootRef (base i t mask ctrl)

local notation "P₀" => (factory I f C n normal L sign slots rootRef rootReference prepare estimate repair)

set_option maxHeartbeats 1200000 in
private theorem trial_word_law (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (reached : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f)
      (OwfCommit.V19RootCoverage.cut I f n i))
    (ω : Ω) (σ : State (dim J₀ slots rootRef)) (head : BlankAt J₀ slots rootRef 0 σ.density) :
    Quantum.law ((base i t mask ctrl).trial ω) σ =
      Quantum.law (V19PrivateRootTrial.instrument I f C₁ (R I f) n i normal L₁ sign positive t mask ctrl) σ := by
  let p := selected i t mask ctrl
  have raw := V19CommonPhysicalRoot.trial_law N₀ none slots rootRef (prepare p) (estimate p) (repair p) p ω σ head
  have nativeEq := V19CommonPhysicalRoot.selected_native I f C n normal L sign positive i t mask ctrl reached
  have senderEq := V19HeavyWorkspaceContinuation.retained_sender J₀ slots rootRef 0 σ
  have lifted := V19HeavyReflectedMarginal.rootWord_law I f C M₁ O₁ B₁ (R I f) n i L sign positive normal t mask ctrl σ
  exact raw.trans ((congrArg (fun J => Quantum.law J (V19HeavyRetainedRead.sender J₀ slots rootRef 0 σ)) nativeEq).trans
    ((congrArg (Quantum.law (V19PrivateRootTrial.instrument I f C (R I f) n i normal L sign positive t mask ctrl))
      senderEq.symm).trans lifted.symm))

set_option maxHeartbeats 1500000 in
/-- The fresh physical factory reads the native word on its own supported
stopped posterior, with no window premise on the entry state. -/
theorem stopped_word_law (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (reached : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f)
      (OwfCommit.V19RootCoverage.cut I f n i))
    (W : ℕ) [NeZero W] (capacity : W ≤ slots)
    (ρ : State (dim J₀ slots rootRef)) {z : StoppedOutcome Ω E (Bits (F.width n)) W}
    {σ : State (dim J₀ slots rootRef)}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((P₀ i t mask ctrl).liveStopped W) ρ).support) :
    Quantum.law ((P₀ i t mask ctrl).trial z.1) σ =
      Quantum.law (V19PrivateRootTrial.instrument I f C₁ (R I f) n i normal L₁ sign positive t mask ctrl) σ := by
  let p := selected i t mask ctrl
  have head : BlankAt J₀ slots rootRef 0 σ.density :=
    V19FreshRootStopped.stopped_blank slots rootRef (V19HeavyCommonWorkspace.atPrefix N₀ p)
      (prepare p) (estimate p) (repair p) W capacity ρ seen
  exact trial_word_law I f C n normal L sign slots rootRef rootReference prepare estimate repair
    i t mask ctrl reached z.1 σ head

variable (blank : Fin (V19CommonPhysicalRoot.Bank (V19CommonPhysicalRoot.nativeFamily I f C n normal L sign
  (OwfCommit.V19PublicModel.positive I f normal)) none slots rootRef))
  (accuracy b estimates ref : ℕ) (reference : Fin ref)

local notation "W₀" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n accuracy + 1)
local notation "T₀" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n accuracy + 1)
local notation "bank" => (V19HeavyBankSize.capacity I f n T₀)
local notation "S₀" => (OwfCommit.V19HeavyOperationalRecorder.anchor I f C₁ n normal L₁ sign P₀ blank accuracy)
local notation "C₂" => (retainedCircuit C₁ S₀ bank ref reference)
local notation "O₂" => (Layout.product (Circuit.output C₁) (retainedCount S₀ bank ref))
local notation "B₂" => (retainedBlank S₀ bank ref reference)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 1800 in
/-- The actual recorder with the fresh root factory has the reached word
law using one root stop range of private slots. -/
theorem reachedRootLaw
    (est : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) (Circuit.memory C₁))
    (rep : V19HeavyOperationalRecorder.SourceRepair I f C₁ n normal L₁ sign P₀ blank accuracy b estimates)
    (capacity : W₀ ≤ slots) :
    V19HeavyOperationalRecorder.ReachedRootLaw I f C₁ n normal L₁ sign P₀ blank accuracy b estimates ref reference est rep := by
  intro comp j
  dsimp only
  intro m seen z stopped
  let i := V19MarkedDecomposition.componentCopies (A I f) n comp j
  have wideMask := V19CommonPhysicalRoot.preRoot_mem I f C₂ n normal _ _ _ comp i seen
  have innerMask := (V19CommonPhysicalRoot.masks_lift C₁ (retainedLayout S₀ bank ref) O₂ B₂ (A I f) n (R I f)
    (OwfCommit.V19RootCoverage.cut I f n i)) ▸ wideMask
  have reached := (V19CommonPhysicalRoot.masks_lift C M₁ O₁ B₁ (A I f) n (R I f)
    (OwfCommit.V19RootCoverage.cut I f n i)) ▸ innerMask
  have innerStop := V19CommonRootReachBanks.lifted_stop_support S₀ bank ref (P₀ i m.transcript m.packet m.control)
    W₀ m.state stopped
  exact stopped_word_law I f C n normal L sign slots rootRef rootReference prepare estimate repair
    i m.transcript m.packet m.control reached W₀ capacity ((retainedLayout S₀ bank ref).reducedState m.state) innerStop

end
end OwfCommit.V19FreshRootReadout
