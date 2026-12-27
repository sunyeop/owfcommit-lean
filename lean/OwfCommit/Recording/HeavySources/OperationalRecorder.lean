import OwfCommit.Recording.HeavySources.PublicRecorder

/-! The scheduled recorder can run a supplied physical root plan as-is. Its
word-read law is checked on the reduced states of actual reached stops. -/
namespace OwfCommit.HeavyOperationalRecorder

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open SourceStopExecution PublicHashKey NativeCoverage HeavyWorkspaceSender RootCoverage
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.RecordedBindingBound.LocalRepair from OwfCommit.Binding.Reduction.RecordedBindingBound
open private OwfCommit.HeavyPublicRecorder.trialPred OwfCommit.HeavyPublicRecorder.stopPred
  OwfCommit.HeavyPublicRecorder.padPred OwfCommit.HeavyPublicRecorder.initialRaw
  OwfCommit.HeavyPublicRecorder.inertPrefix from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Centers := Fin ((A I f).componentsPred n + 1)
private abbrev Sites := ProtectedMiss.sitesAt I f n
private abbrev Seeds (b : ℕ) := 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "R₀" => ExchangeGrammar.rule I.wire f

variable (normal : (A I f).normal n = true) (L : InstrumentReflection.Implementation C) (sign : Bool)
  {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) C.memory)

variable (blank : Fin C.memory) (accuracy : ℕ)
  (b estimates ref : ℕ) (reference : Fin ref)

local notation "W₀" => OwfCommit.HeavyPublicRecorder.trialPred I f n accuracy + 1
local notation "T₀" => OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy + 1
local notation "padded₀" => OwfCommit.HeavyPublicRecorder.padPred I f n + 1
local notation "bank" => HeavyBankSize.capacity I f n T₀
local notation "goodLength" => OwfCommit.PublicModel.positive I f normal

private abbrev Raw := RawSource.Raw T₀ padded₀ estimates (Seeds (d := d) n b)
  (ProtectedMiss.indicesAt n) (2^b)

private abbrev anchor := HeavyCommonWorkspace.atPrefix
  (HeavySharedRecorder.family I f C n normal factory goodLength L sign blank W₀) none
local notation "A₀" => anchor I f C n normal L sign factory blank accuracy
local notation "memLayout" => retainedLayout A₀ bank ref
local notation "outLayout" => Layout.product C.output (retainedCount A₀ bank ref)
local notation "bankBlank" => retainedBlank A₀ bank ref reference
local notation "C₊" => HeavySharedRecorder.circuit I f C n normal factory goodLength L sign blank W₀ bank ref reference
local notation "L₊" => HeavyWorkspaceReflection.implementation C memLayout outLayout bankBlank L
local notation "root" => HeavyReachableWindow.rootFamily I f C n normal factory goodLength L sign blank W₀ b bank ref
  (fun i t m c (_ : Raw (d := d) I f n accuracy b estimates) => factory i t m c)

/-- The repair acts locally on the actual source lookahead register. -/
abbrev SourceRepair :=
  Copy I f n → Transcript → C.Control →
    HeavyCyclicOperations.Repair (d := d) n b (estimates := estimates) (padded := padded₀)
      (C.memory * InstrumentDilation.workspace A₀)

variable
  (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : SourceRepair I f C n normal L sign factory blank accuracy b estimates)

local notation "physicalOps₀" => HeavyCyclicOperations.operations I f C n normal factory goodLength L sign blank W₀ b bank ref reference estimate repair
local notation "init" => OwfCommit.HeavyPublicRecorder.initialRaw (d := d) I f n accuracy b estimates

/-- The sender, source operations, root recorder and reflection all use
one retained register layout, with the manuscript's public counts. -/
def recorder : PublicModel.Recorder I f n normal sign where
  circuit := C₊
  trialsPred := OwfCommit.HeavyPublicRecorder.trialPred I f n accuracy
  stopsPred := OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy
  paddedPred := OwfCommit.HeavyPublicRecorder.padPred I f n
  estimates := estimates
  fingerprintBits := b
  Outcome := Ω
  Estimate := E
  finiteOutcome := inferInstance
  finiteEstimate := inferInstance
  ops := physicalOps₀
  initial := init
  base := root
  reflects := L₊

local notation "Q" => recorder I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair

theorem scheduled :
    (Q).W = PublicModelSchedule.trials I f n accuracy ∧
      (Q).T = PublicModelSchedule.stops I f n accuracy ∧
      (Q).padded = PublicModelSchedule.paddedSlots I f n := by
  change W₀ = _ ∧ T₀ = _ ∧ padded₀ = _
  exact ⟨Nat.sub_add_cancel (Nat.succ_le_of_lt (by unfold PublicModelSchedule.trials; positivity)),
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by unfold PublicModelSchedule.stops; positivity)),
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by unfold PublicModelSchedule.paddedSlots; positivity))⟩

private theorem pads : Sites I f n ≤ (Q).padded := by
  rw [(scheduled I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair).2.2]
  exact PendingSelection.le_padded _

local notation "nativeSmall" => PrivateRootTrial.instrument I f C R₀ n
local notation "rawPlan" => NativeCoverage.rawBase I f C₊ n root
local notation "actualOps" => NativeCoverage.physicalOps I f C₊ n physicalOps₀
local notation "actualInit" => NativeCoverage.rawInit I f n init (sites := Sites I f n)

/-- The supplied first, reverse, estimate, trial and repair operations are
lifted together on the same sender-memory coordinates. -/
theorem base_apply (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (z : Raw (d := d) I f n accuracy b estimates) :
    (Q).base i t mask ctrl z = HeavyReachableWindow.liftPlan A₀ bank ref (factory i t mask ctrl) := rfl

/-- Compare only the fresh label probabilities at the reduced posteriors of
the actual reachable root stops. The selected `Ω` and posterior remain paired. -/
def ReachedRootLaw : Prop :=
  ∀ (component : Centers I f n) (j : Fin ((A I f).repetitionsPred n+1)),
    let i := MarkedDecomposition.componentCopies (A I f) n component j
    ∀ m, some m ∈ (preRootLaw I f C₊ n normal actualOps actualInit rawPlan component i (W := W₀)).support →
      ∀ z ∈ (stoppedRoot I f C₊ n rawPlan i m).support,
        Quantum.law ((factory i m.transcript m.packet m.control).trial z.1.1) ((memLayout).reducedState z.2) =
          Quantum.law (nativeSmall i normal L sign goodLength m.transcript m.packet m.control)
            ((memLayout).reducedState z.2)

/-- Partial trace transfers the supported law to the enlarged native sender. -/
theorem rootRead
    (law : ReachedRootLaw I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair) :
    NativeOnStops I f (Q).circuit n normal (Q).ops (Q).reflects sign goodLength (Q).initial (Q).base (W := (Q).W) := by
  intro component j
  dsimp only
  intro m reached z stopped
  let i := MarkedDecomposition.componentCopies (A I f) n component j
  let P := (factory i m.transcript m.packet m.control).trial z.1.1
  change Quantum.law (HeavyWorkspaceSender.instrument memLayout P) z.2 =
    Quantum.law (PrivateRootTrial.instrument I f C₊ R₀ n i normal L₊ sign goodLength
      m.transcript m.packet m.control) z.2
  exact (HeavyWorkspaceContinuation.law_lift memLayout P z.2).trans
    ((law component j m reached z stopped).trans
      (HeavyReflectedMarginal.rootWord_law I f C memLayout outLayout bankBlank R₀ n i L sign goodLength normal
        m.transcript m.packet m.control z.2).symm)

/-- The source readout is the actual enlarged reflection law conditional
on the actual capture, with the native chronological workspace allocation. -/
theorem sourceRead (c : Centers I f n) (i : Copy I f n) :
    HeavyReadout.Readout I f (Q).circuit n normal (Q).b (Q).ops (Q).initial (Q).base goodLength
      (Q).reflects sign c i (W := (Q).W) := by
  change HeavyReadout.Readout I f C₊ n normal b physicalOps₀ init root goodLength L₊ sign c i (W := W₀)
  exact HeavyNativeReadout.readout I f C n normal factory goodLength L sign blank W₀ b ref reference
    estimate repair init (OwfCommit.HeavyPublicRecorder.inertPrefix I f C n b estimates) c i

/-- Reach-local repair guarantees on the actual root, after the selected
mask and its protected source history have been generated. -/
abbrev RootRepair :=
  OwfCommit.RecordedBindingBound.LocalRepair I f (Q).circuit n normal (Q).ops (Q).initial (Q).base
    sign goodLength (LoggedFingerprint.fingerprint (d n) b) (W := (Q).W)

/-- Complete the validity of the physical recorder with its reached root
word law and its local repair guarantees. -/
def valid
    (law : ReachedRootLaw I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair)
    (localRepair : RootRepair I f C n normal L sign factory blank accuracy b estimates ref reference
      estimate repair) : (Q).Valid where
  pads := pads I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair
  rootRead := rootRead I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair law
  sourceRead := fun c j => sourceRead I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair
    c (MarkedDecomposition.componentCopies (A I f) n c j)
  fingerprint := by
    intro c j p _
    exact HeavyCyclicOperations.fingerprint I f C n normal factory goodLength L sign blank W₀ b bank ref reference
      estimate repair (MarkedDecomposition.componentCopies (A I f) n c j) p.transcript p.control
  repair := localRepair

/-- The original convenience constructor is the specialization in which
the supplied plan already uses the native reading instrument. -/
theorem native_specialization
    (template : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
    (nativeRepair : HeavyPublicRecorder.SourceRepair I f C n normal L sign template blank accuracy b estimates) :
    recorder I f C n normal L sign (HeavyPublicRecorder.nativeFactory I f C n normal L sign template)
      blank accuracy b estimates ref reference estimate nativeRepair =
    HeavyPublicRecorder.recorder I f C n normal L sign template blank accuracy b estimates ref reference
      estimate nativeRepair := rfl

end
end OwfCommit.HeavyOperationalRecorder
