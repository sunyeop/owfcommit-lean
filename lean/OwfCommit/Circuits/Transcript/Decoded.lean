import OwfCommit.Circuits.Transcript.Views
import OwfCommit.Circuits.Transcript.ReplayLabels

/-!
# Decoded event lists, including the private register and reference

The physical readout produces the canonical event encoding. The choice
of a finite statistic below is free and can be made afterwards. Its own
running time is not part of the bound on producing the event list.
-/
namespace OwfCommit.TranscriptCircuit.Recorder

open ArgumentReduction ClassicalInteraction RelationExecution OutputChannel
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm)
open TranscriptBridge (attach sourceViews Update feed sector Event fullReal fullViews logFor)
open TranscriptBuffer (Processor relabel relabel_apply)
open CompiledViews (withReference)
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option maxRecDepth 3100

variable {K R} (D : WitnessPreservingReduction K R) (T : Recorder) (A : Subject)
  (P : BitProtocol) (B : Algorithm) (n : ℕ) (X : TrueSample R)
  (hd : 2^Nat.clog 2 X.privateDim = X.privateDim)
  {H : Processor} (L : SlotsDecoder H) {m : ℕ} (g : List Event → Fin m)

local notation "read₀" => L.read n (room D T n X.statement X.privateDim)
local notation "log₀" => logFor A.system A.verifier P n D X
local notation "sim₀" => simulate D T B n X.statement X.privateDim hd

def decoded : ReceiverViews :=
  Channel.mapViews (views D T A P B n X hd)
    (withReference (relabel X.privateDim (g ∘ read₀)) X.referenceDim)

theorem decoded_le :
    (decoded D T A P B n X hd L g).traceDistance ≤ (views D T A P B n X hd).traceDistance :=
  Channel.traceDistance_mapViews_le _ _

theorem decoded_simulated :
    (decoded D T A P B n X hd L g).state true =
      (withReference (relabel X.privateDim (g ∘ read₀)) X.referenceDim).apply
        ((withReference sim₀ X.referenceDim).apply (jointToOperator X.initial)) := by
  change (withReference (relabel X.privateDim (g ∘ read₀)) X.referenceDim).apply
    ((views D T A P B n X hd).state true) = _
  rw [simulated]

variable (ok : Correct T A P)
include hd ok

theorem event (es : List Event) :
    (∑ c with read₀ c = es, sector c c (realState D T A P n X)) =
      ∑ j with (log₀).decode j = es, sector j j (fullReal A.system A.verifier P n D X) :=
  Replay.event_sector D A.system A.verifier P n X _ read₀ (realState D T A P n X)
    (replay D T A P n X hd H ok L) es

theorem decoded_real :
    (decoded D T A P B n X hd L g).state false =
      (withReference (relabel X.privateDim (g ∘ (log₀).decode)) X.referenceDim).apply
        ((fullViews A.system A.verifier P n D X).state false) := by
  change (withReference (relabel X.privateDim (g ∘ read₀)) X.referenceDim).apply
    ((views D T A P B n X hd).state false) = _
  rw [real]
  exact Replay.labels D A.system A.verifier P n X _ read₀ (realState D T A P n X)
    (replay D T A P n X hd H ok L) g

theorem decoded_online (δ : Update m) (a : Fin m) :
    (decoded D T A P B n X hd L (feed δ a)).state false =
      (sourceViews D A.system A.verifier P n X δ a).state false := by
  change (withReference (relabel X.privateDim (feed δ a ∘ read₀)) X.referenceDim).apply
    ((views D T A P B n X hd).state false) = _
  rw [real,relabel_apply,TranscriptBridge.source_real,replay D T A P n X hd H ok L]
  rfl

theorem decoded_full :
    (decoded D T A P B n X hd L (feed (log₀).update (log₀).initial)).state false =
      (fullViews A.system A.verifier P n D X).state false :=
  decoded_online D T A P B n X hd L ok _ _

end
end OwfCommit.TranscriptCircuit.Recorder
