import V19RecordProofAction
import V19RecordProofCodec
import V19PhysicalSender

/-! On the physical sender the source log is read by the proof analysis only.
The following identities preserve the full quantum operation conditioned on
each visible classical report. They allow implementations to carry the list
table through successive sends without storing the auxiliary candidate log. -/
namespace OwfCommit.V19RecordProofErase

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open V19HeavyParentInstrument V19PropagateProof V19ResponderProofEmbed
open V19ScheduledRecorder V19SourceAbort V19PrivateStopping V19PublicKey
open V19RecordProofAction V19RecordProofCodec V19SourceInstrument
open RecorderInstrument RecorderMarginals SourceRootReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19HeavyCollisionProgram.recording from V19HeavyCollisionProgram
open private OwfCommit.V19OrderedRecorder.postAction OwfCommit.V19OrderedRecorder.setList from V19OrderedRecorder
open private OwfCommit.V19RawSource.physicalOps OwfCommit.V19RawSource.rawRoot from V19RawSource
open private OwfCommit.V19SourceAbort.saveAt from V19SourceAbort

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool}
  (Q : V19PublicModel.Recorder I f n normal sign)

local notation "A" => V19Grid.schedule I.wire f
local notation "Clock" => V19OrderedRecorder.SourceClock.native I.wire f n normal
local notation "RawOps" => OwfCommit.V19RawSource.physicalOps A n Q.ops
local notation "RawRoot" => OwfCommit.V19RawSource.rawRoot I f Q.circuit n Q.base
local notation "Copy" => Fin ((A).copies.count n)
local notation "Comp" => Fin ((A).componentsPred n + 1)

abbrev data (c : Comp) := OwfCommit.V19HeavyCollisionProgram.recording Q c

abbrev Lists := Table ((A).copies.count n) Q.W (F.width n)

def Silent : Prop :=
  ∀ i t m c log, Q.base i t m c log = Q.base i t m c (Q.initial i)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))

abbrev post :=
  OwfCommit.V19OrderedRecorder.postAction (F := F) (C := Q.circuit) (W := Q.W)
    A n (componentActive A n c)
    (OwfCommit.V19RawSource.rawRoot I f Q.circuit n Q.base (sites := V19ProtectedMiss.sitesAt I f n)) some

@[simp] theorem post_eq : (data Q c).postSend = some (post Q c) := rfl

abbrev projected (mem : (data Q c).Memory) : Lists Q := mem.lists

def sourceSite (j : ℕ) :=
  (V19OrderedRecorder.sourceAt A n Clock j).filter (componentActive A n c)

def rootSite (j : ℕ) := (scheduled A n (j+1)).filter (componentActive A n c)

theorem physical_silent (k b : ℕ) (C : Circuit) (U : V19InstrumentReflection.Implementation C) :
    Silent ((((V19PhysicalSender.parameters I f n normal sign k C U).setup b).input b).native.recorder) :=
  fun _ _ _ _ _ => rfl

end
end OwfCommit.V19RecordProofErase

