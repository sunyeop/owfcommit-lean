import OwfCommit.Recording.Controller.Action
import OwfCommit.Recording.Controller.Codec
import OwfCommit.Model.PhysicalSender

/-! On the physical sender the source log is read by the proof analysis only.
The following identities preserve the full quantum operation conditioned on
each visible classical report. They allow implementations to carry the list
table through successive sends without storing the auxiliary candidate log. -/
namespace OwfCommit.RecorderControllerErase

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open HeavyParentInstrument EffectBound ResponseSamplerEmbed
open PreKeyRecorder SourceAbort PrivateStopping PublicHashKey
open RecorderControllerAction RecorderControllerCodec SourceInstrument
open RecorderInstrument RecorderMarginals SourceRootReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.HeavyCollisionProgram.recording from OwfCommit.Recording.HeavySources.CollisionProgram
open private OwfCommit.OrderedRecorder.postAction OwfCommit.OrderedRecorder.setList from OwfCommit.Binding.Ordered.OrderedRecorder
open private OwfCommit.RawSource.physicalOps OwfCommit.RawSource.rawRoot from OwfCommit.Extraction.RawSource
open private OwfCommit.SourceAbort.saveAt from OwfCommit.Extraction.SourceAbort

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (Q : PublicModel.Recorder I f n normal sign)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "Clock" => OrderedRecorder.SourceClock.native I.wire f n normal
local notation "RawOps" => OwfCommit.RawSource.physicalOps A n Q.ops
local notation "RawRoot" => OwfCommit.RawSource.rawRoot I f Q.circuit n Q.base
local notation "Copy" => Fin ((A).copies.count n)
local notation "Comp" => Fin ((A).componentsPred n + 1)

abbrev data (c : Comp) := OwfCommit.HeavyCollisionProgram.recording Q c

abbrev Lists := Table ((A).copies.count n) Q.W (F.width n)

def Silent : Prop :=
  ∀ i t m c log, Q.base i t m c log = Q.base i t m c (Q.initial i)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))

abbrev post :=
  OwfCommit.OrderedRecorder.postAction (F := F) (C := Q.circuit) (W := Q.W)
    A n (componentActive A n c)
    (OwfCommit.RawSource.rawRoot I f Q.circuit n Q.base (sites := ProtectedMiss.sitesAt I f n)) some

@[simp] theorem post_eq : (data Q c).postSend = some (post Q c) := rfl

abbrev projected (mem : (data Q c).Memory) : Lists Q := mem.lists

def sourceSite (j : ℕ) :=
  (OrderedRecorder.sourceAt A n Clock j).filter (componentActive A n c)

def rootSite (j : ℕ) := (scheduled A n (j+1)).filter (componentActive A n c)

theorem physical_silent (k b : ℕ) (C : Circuit) (U : InstrumentReflection.Implementation C) :
    Silent ((((PhysicalSender.parameters I f n normal sign k C U).setup b).input b).native.recorder) :=
  fun _ _ _ _ _ => rfl

end
end OwfCommit.RecorderControllerErase
