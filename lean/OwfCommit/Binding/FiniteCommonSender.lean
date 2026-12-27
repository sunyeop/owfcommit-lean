import OwfCommit.Circuits.Gates.FiniteGateCompiler
import OwfCommit.Recording.Roots.CommonRootReadout

/-! The sender with a common bank for all root trials, as an input to the
public compiler. The word test is justified on the receiver's actual
stopped states. -/
namespace OwfCommit.FiniteCommonSender

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open RetainedWorkspace PublicHashKey
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev grid := ProtocolGrid.schedule I.wire f
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
variable (h : (grid I f).normal n = true) (L : InstrumentReflection.Implementation C)
  (sign : Bool) (slots ref : ℕ) [NeZero slots] (rootReference : Fin ref)
local notation "positive" => (OwfCommit.PublicModel.positive I f h)
local notation "native" => (CommonPhysicalRoot.nativeFamily I f C n h L sign positive)
local notation "J" => (HeavyCommonWorkspace.atPrefix native none)
local notation "inner" => (HeavyWorkspaceSender.retainedCircuit C J slots ref rootReference)
local notation "reflected" => (CommonRootReadout.reflection I f C n h L sign slots ref rootReference)
variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : Option (CommonPhysicalRoot.Context I f C n) → Instrument Ω C.memory)
  (estimate : Option (CommonPhysicalRoot.Context I f C n) → Ω → Instrument E C.memory)
  (repair : Option (CommonPhysicalRoot.Context I f C n) → Ω → E →
    Operator (CommonPhysicalRoot.Bank
      (CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.PublicModel.positive I f h)) none slots ref) →
    Instrument Unit (CommonPhysicalRoot.Working
      (CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.PublicModel.positive I f h)) none))
  (blank : Fin (CommonPhysicalRoot.Bank
    (CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.PublicModel.positive I f h)) none slots ref))
  (aux : ℕ) (reference : Fin aux)

local notation "rootFactory" => (CommonRootReadout.factory I f C n h L sign slots ref rootReference prepare estimate repair)

/-- The common-bank root factory and its actual reflected circuit, prior to
installing the scheduled source estimator. -/
def sender : FiniteGateCompiler.Sender I f n where
  circuit := inner
  reflects := reflected
  Outcome := Ω
  Estimate := E
  finiteOutcome := inferInstance
  finiteEstimate := inferInstance
  factory := by
    intro i t m ctrl
    exact rootFactory i t m ctrl
  blank := blank
  ref := aux
  reference := reference

open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder
open private OwfCommit.HeavyPublicRecorder.stopPred OwfCommit.HeavyPublicRecorder.trialPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable (k b : ℕ)
local notation "S" => (sender I f C n h L sign slots ref rootReference prepare estimate repair blank aux reference)
local notation "X" => FiniteGateCompiler.Sender.install I f (S) h sign k b
local notation "anchor" => (OwfCommit.HeavyOperationalRecorder.anchor I f inner n h reflected sign rootFactory blank k)
local notation "T" => (OwfCommit.HeavyPublicRecorder.stopPred I f n k + 1)
local notation "W" => (OwfCommit.HeavyPublicRecorder.trialPred I f n k + 1)

/-- For the installed source and the physical root in this sender, word
agreement follows from the source branch matrices and the public slot count. -/
theorem reached_word
    (locality : CommonRootReach.SourceLocal I f C n J slots ref anchor
      (HeavyBankSize.capacity I f n T) aux
      (NativeCoverage.physicalOps I f (X).native.recorder.circuit n (X).native.recorder.ops))
    (capacity : (grid I f).copies.count n * W ≤ slots) : (X).native.ReachedRootLaw :=
  CommonRootReadout.reachedRootLaw I f C n h L sign slots ref rootReference prepare estimate repair
    blank k b _ aux reference (X).native.estimate (X).repair locality capacity

end
end OwfCommit.FiniteCommonSender
