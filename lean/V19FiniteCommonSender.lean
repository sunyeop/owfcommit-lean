import V19FiniteGateCompiler
import V19CommonRootReadout

/-! The sender with a common bank for all root trials, as an input to the
public compiler. The word test is justified on the receiver's actual
stopped states. -/
namespace OwfCommit.V19FiniteCommonSender

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open V19RetainedWorkspace V19PublicKey
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev grid := V19Grid.schedule I.wire f
open private OwfCommit.V19PublicModel.positive from V19PublicModel
variable (h : (grid I f).normal n = true) (L : V19InstrumentReflection.Implementation C)
  (sign : Bool) (slots ref : ℕ) [NeZero slots] (rootReference : Fin ref)
local notation "positive" => (OwfCommit.V19PublicModel.positive I f h)
local notation "native" => (V19CommonPhysicalRoot.nativeFamily I f C n h L sign positive)
local notation "J" => (V19HeavyCommonWorkspace.atPrefix native none)
local notation "inner" => (V19HeavyWorkspaceSender.retainedCircuit C J slots ref rootReference)
local notation "reflected" => (V19CommonRootReadout.reflection I f C n h L sign slots ref rootReference)
variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : Option (V19CommonPhysicalRoot.Context I f C n) → Instrument Ω C.memory)
  (estimate : Option (V19CommonPhysicalRoot.Context I f C n) → Ω → Instrument E C.memory)
  (repair : Option (V19CommonPhysicalRoot.Context I f C n) → Ω → E →
    Operator (V19CommonPhysicalRoot.Bank
      (V19CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.V19PublicModel.positive I f h)) none slots ref) →
    Instrument Unit (V19CommonPhysicalRoot.Working
      (V19CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.V19PublicModel.positive I f h)) none))
  (blank : Fin (V19CommonPhysicalRoot.Bank
    (V19CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.V19PublicModel.positive I f h)) none slots ref))
  (aux : ℕ) (reference : Fin aux)

local notation "rootFactory" => (V19CommonRootReadout.factory I f C n h L sign slots ref rootReference prepare estimate repair)

/-- The common-bank root factory and its actual reflected circuit, prior to
installing the scheduled source estimator. -/
def sender : V19FiniteGateCompiler.Sender I f n where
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

open private OwfCommit.V19HeavyOperationalRecorder.anchor from V19HeavyOperationalRecorder
open private OwfCommit.V19HeavyPublicRecorder.stopPred OwfCommit.V19HeavyPublicRecorder.trialPred from V19HeavyPublicRecorder

variable (k b : ℕ)
local notation "S" => (sender I f C n h L sign slots ref rootReference prepare estimate repair blank aux reference)
local notation "X" => V19FiniteGateCompiler.Sender.install I f (S) h sign k b
local notation "anchor" => (OwfCommit.V19HeavyOperationalRecorder.anchor I f inner n h reflected sign rootFactory blank k)
local notation "T" => (OwfCommit.V19HeavyPublicRecorder.stopPred I f n k + 1)
local notation "W" => (OwfCommit.V19HeavyPublicRecorder.trialPred I f n k + 1)

/-- For the installed source and the physical root in this sender, word
agreement follows from the source branch matrices and the public slot count. -/
theorem reached_word
    (locality : V19CommonRootReach.SourceLocal I f C n J slots ref anchor
      (V19HeavyBankSize.capacity I f n T) aux
      (V19NativeCoverage.physicalOps I f (X).native.recorder.circuit n (X).native.recorder.ops))
    (capacity : (grid I f).copies.count n * W ≤ slots) : (X).native.ReachedRootLaw :=
  V19CommonRootReadout.reachedRootLaw I f C n h L sign slots ref rootReference prepare estimate repair
    blank k b _ aux reference (X).native.estimate (X).repair locality capacity

end
end OwfCommit.V19FiniteCommonSender
