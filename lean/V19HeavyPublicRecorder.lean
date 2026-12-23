import V19HeavyReflectedMarginal
import V19HeavyNativeReadout
import V19PublicModelSchedule

/-! Assemble the scheduled physical recorder on the shared retained sender.
The root trial is compiled from the actual native post-mask word read. -/
namespace OwfCommit.V19HeavyPublicRecorder

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open SourceStopExecution V19PublicKey V19NativeCoverage V19HeavyWorkspaceSender
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19RecordedBindingBound.LocalRepair from V19RecordedBindingBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Centers := Fin ((A I f).componentsPred n + 1)
private abbrev Sites := V19ProtectedMiss.sitesAt I f n
private abbrev Seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b
local notation "R₀" => V19Abort.rule I.wire f

variable (normal : (A I f).normal n = true) (L : V19InstrumentReflection.Implementation C) (sign : Bool)
  {Ω E : Type} [Fintype Ω] [Fintype E]
  (template : Copy I f n → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) C.memory)

/-- Supply only the root preparation, estimate, reversal and repair from
the template. Each trial uses independent native receiver randomness. -/
def nativeFactory (i : Copy I f n) (t : Transcript) (m : Message) (c : C.Control) :
    Plan Ω E (Bits (F.width n)) C.memory :=
  let read := V19PrivateRootTrial.instrument I f C R₀ n i normal L sign
    (OwfCommit.V19PublicModel.positive I f normal) t m c
  { template i t m c with trial := fun _ => read }

variable (blank : Fin C.memory) (accuracy : ℕ)
  (b estimates ref : ℕ) (reference : Fin ref)

private abbrev trialPred := V19PublicModelSchedule.trials I f n accuracy - 1
private abbrev stopPred := V19PublicModelSchedule.stops I f n accuracy - 1
private abbrev padPred := V19PublicModelSchedule.paddedSlots I f n - 1
local notation "W₀" => trialPred I f n accuracy + 1
local notation "T₀" => stopPred I f n accuracy + 1
local notation "padded₀" => padPred I f n + 1
local notation "bank" => V19HeavyBankSize.capacity I f n T₀
local notation "factory" => nativeFactory I f C n normal L sign template
local notation "goodLength" => OwfCommit.V19PublicModel.positive I f normal

private abbrev Raw := V19RawSource.Raw T₀ padded₀ estimates (Seeds (d := d) n b)
  (V19ProtectedMiss.indicesAt n) (2^b)

private def initialRaw : Copy I f n → Raw (d := d) I f n accuracy b estimates :=
  fun _ => ⟨0,[],none⟩

private abbrev anchor := V19HeavyCommonWorkspace.atPrefix
  (V19HeavySharedRecorder.family I f C n normal factory goodLength L sign blank W₀) none
local notation "A₀" => anchor I f C n normal L sign template blank accuracy
local notation "memLayout" => retainedLayout A₀ bank ref
local notation "outLayout" => Layout.product C.output (retainedCount A₀ bank ref)
local notation "bankBlank" => retainedBlank A₀ bank ref reference
local notation "C₊" => V19HeavySharedRecorder.circuit I f C n normal factory goodLength L sign blank W₀ bank ref reference
local notation "L₊" => V19HeavyWorkspaceReflection.implementation C memLayout outLayout bankBlank L
local notation "root" => V19HeavyReachableWindow.rootFamily I f C n normal factory goodLength L sign blank W₀ b bank ref
  (fun i t m c (_ : Raw (d := d) I f n accuracy b estimates) => factory i t m c)

/-- The repair acts locally on the actual source lookahead register. -/
abbrev SourceRepair :=
  Copy I f n → Transcript → C.Control →
    V19HeavyCyclicOperations.Repair (d := d) n b (estimates := estimates) (padded := padded₀)
      (C.memory * InstrumentDilation.workspace A₀)

variable
  (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : SourceRepair I f C n normal L sign template blank accuracy b estimates)

local notation "physicalOps₀" => V19HeavyCyclicOperations.operations I f C n normal factory goodLength L sign blank W₀ b bank ref reference estimate repair
local notation "init" => initialRaw (d := d) I f n accuracy b estimates

/-- The sender, source operations, root recorder and reflection all use
one retained register layout, with the manuscript's public counts. -/
def recorder : V19PublicModel.Recorder I f n normal sign where
  circuit := C₊
  trialsPred := trialPred I f n accuracy
  stopsPred := stopPred I f n accuracy
  paddedPred := padPred I f n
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

local notation "Q" => recorder I f C n normal L sign template blank accuracy b estimates ref reference estimate repair

theorem scheduled :
    (Q).W = V19PublicModelSchedule.trials I f n accuracy ∧
      (Q).T = V19PublicModelSchedule.stops I f n accuracy ∧
      (Q).padded = V19PublicModelSchedule.paddedSlots I f n := by
  change W₀ = _ ∧ T₀ = _ ∧ padded₀ = _
  exact ⟨Nat.sub_add_cancel (Nat.succ_le_of_lt (by unfold V19PublicModelSchedule.trials; positivity)),
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by unfold V19PublicModelSchedule.stops; positivity)),
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by unfold V19PublicModelSchedule.paddedSlots; positivity))⟩

private theorem pads : Sites I f n ≤ (Q).padded := by
  rw [(scheduled I f C n normal L sign template blank accuracy b estimates ref reference estimate repair).2.2]
  exact V19PendingSelection.le_padded _

/-- The root measurement law holds on every retained density and every
root outcome. The stopped-support condition introduces no extra premise. -/
theorem rootRead :
    NativeOnStops I f (Q).circuit n normal (Q).ops (Q).reflects sign goodLength (Q).initial (Q).base (W := (Q).W) := by
  intro component j
  dsimp only
  intro m _ z _
  let i := V19MarkedDecomposition.componentCopies (A I f) n component j
  let N := V19PrivateRootTrial.instrument I f C R₀ n i normal L sign goodLength m.transcript m.packet m.control
  change Quantum.law (V19HeavyWorkspaceSender.instrument memLayout N) z.2 =
    Quantum.law (V19PrivateRootTrial.instrument I f C₊ R₀ n i normal L₊ sign goodLength
      m.transcript m.packet m.control) z.2
  exact (V19HeavyWorkspaceContinuation.law_lift memLayout N z.2).trans
    (V19HeavyReflectedMarginal.rootWord_law I f C memLayout outLayout bankBlank R₀ n i L sign goodLength normal
      m.transcript m.packet m.control z.2).symm


/-- These operations supply the reduced row type for the proof at the source cut. -/
private def inertPrefix : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations (Sites I f n) padded₀ C.memory estimates
      (Seeds (d := d) n b) (V19ProtectedMiss.indicesAt n) (2^b) (Bits (d n)) :=
  fun _ _ _ =>
    { estimate := V19TrialDilation.halt none C.memory
      lookahead := 1
      accepted := fun _ => false
      index := fun _ _ => ⟨0,by positivity⟩
      image := fun _ _ _ => false
      heavy := fun _ _ => ∅
      fingerprint := V19LoggedFingerprint.fingerprint (d n) b
      repair := fun _ _ _ _ => V19TrialDilation.halt false C.memory }

/-- The source readout is the actual enlarged reflection law conditional
on the actual capture, with the native chronological workspace allocation. -/
theorem sourceRead (c : Centers I f n) (i : Copy I f n) :
    V19HeavyReadout.Readout I f (Q).circuit n normal (Q).b (Q).ops (Q).initial (Q).base goodLength
      (Q).reflects sign c i (W := (Q).W) := by
  change V19HeavyReadout.Readout I f C₊ n normal b physicalOps₀ init root goodLength L₊ sign c i (W := W₀)
  exact V19HeavyNativeReadout.readout I f C n normal factory goodLength L sign blank W₀ b ref reference
    estimate repair init (inertPrefix I f C n b estimates) c i

/-- Reach-local repair guarantees on the actual root, after the selected
mask and its protected source history have been generated. -/
abbrev RootRepair :=
  OwfCommit.V19RecordedBindingBound.LocalRepair I f (Q).circuit n normal (Q).ops (Q).initial (Q).base
    sign goodLength (V19LoggedFingerprint.fingerprint (d n) b) (W := (Q).W)

/-- All physical readout and fingerprint fields are determined by
the shared sender. The local repair guarantees are the validity input. -/
def valid (localRepair : RootRepair I f C n normal L sign template blank accuracy b estimates ref reference
    estimate repair) : (Q).Valid where
  pads := pads I f C n normal L sign template blank accuracy b estimates ref reference estimate repair
  rootRead := rootRead I f C n normal L sign template blank accuracy b estimates ref reference estimate repair
  sourceRead := fun c j => sourceRead I f C n normal L sign template blank accuracy b estimates ref reference estimate repair
    c (V19MarkedDecomposition.componentCopies (A I f) n c j)
  fingerprint := by
    intro c j p _
    exact V19HeavyCyclicOperations.fingerprint I f C n normal factory goodLength L sign blank W₀ b bank ref reference
      estimate repair (V19MarkedDecomposition.componentCopies (A I f) n c j) p.transcript p.control
  repair := localRepair

end
end OwfCommit.V19HeavyPublicRecorder




