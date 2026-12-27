import OwfCommit.Circuits.Transcript.Simulator

/-!
# Uniform accuracy of complete transcript simulation

One negligible bound controls the whole classical and quantum output,
including reference correlations. All finite postprocessings use the
same sample before a statistic is selected. No efficiency claim about
an arbitrary statistic or a proof-only support table is needed.
-/
namespace OwfCommit.TranscriptCircuit.Simulator

open ArgumentReduction ClassicalInteraction RelationExecution OutputChannel
open TranscriptBridge (Event Update feed sector sourceViews logFor fullViews fullReal)
open TranscriptBuffer (Processor relabel)
open CompiledViews (withReference)
open scoped Classical ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 3200

variable {K R} (D : WitnessPreservingReduction K R) {H : Processor}
  (S : Simulator H) (A : Subject) (P : BitProtocol)
  (n : ℕ) (X : TrueSample R) (hd : 2^Nat.clog 2 X.privateDim = X.privateDim)

local notation "T₀" => S.record A
local notation "B₀" => S.algorithm A
local notation "s₀" => Recorder.bank D T₀ n X.statement X.privateDim
local notation "v₀" => Recorder.views D T₀ A P B₀ n X hd
local notation "τ₀" => Recorder.realState D T₀ A P n X
local notation "read₀" => read D S A n X.statement X.privateDim
local notation "L₀" => logFor A.system A.verifier P n D X
local notation "C₀" => channel D S A n X.statement X.privateDim hd

def labels {m : ℕ} (g : List Event → Fin m) :=
  Recorder.decoded D T₀ A P B₀ n X hd S.reader g

structure Accurate (ε : ℝ≥0∞) : Prop where
  raw : (v₀).traceDistance ≤ ε
  actual : (v₀).state false = jointToOperator τ₀
  simulated : (v₀).state true = (withReference C₀ X.referenceDim).apply (jointToOperator X.initial)
  occupied : ∀ c, sector c c τ₀ ≠ 0 → (s₀).Readout H c
  failure : ENNReal.ofReal (readoutFailure D s₀ H B₀ X
    (Recorder.fit D T₀ n X.statement X.privateDim hd)) ≤ ε
  event : ∀ es : List Event, (∑ c with read₀ c = es, sector c c τ₀) =
    ∑ j with (L₀).decode j = es, sector j j (fullReal A.system A.verifier P n D X)
  online : ∀ {m} (δ : Update m) (a : Fin m),
    (labels D S A P n X hd (feed δ a)).state false =
      (sourceViews D A.system A.verifier P n X δ a).state false
  full : (labels D S A P n X hd (feed (L₀).update (L₀).initial)).state false =
    (fullViews A.system A.verifier P n D X).state false
  statistics : ∀ {m} (g : List Event → Fin m),
    let v := labels D S A P n X hd g
    v.state false =
      (withReference (relabel X.privateDim (g ∘ (L₀).decode)) X.referenceDim).apply
        ((fullViews A.system A.verifier P n D X).state false) ∧
    v.state true = (withReference (relabel X.privateDim (g ∘ read₀)) X.referenceDim).apply
      ((withReference C₀ X.referenceDim).apply (jointToOperator X.initial)) ∧
    v.traceDistance ≤ ε
  post : ∀ e (G : Channel (X.privateDim * Recorder.labels D T₀ n X.statement X.privateDim) e),
    (Channel.mapViews v₀ (withReference G X.referenceDim)).traceDistance ≤ ε

theorem accurate {ε : ℝ≥0∞} (h : Recorder.Correct T₀ A P)
    (bound : (v₀).traceDistance ≤ ε) : Accurate D S A P n X hd ε where
  raw := bound
  actual := Recorder.real D T₀ A P B₀ n X hd
  simulated := Recorder.simulated D T₀ A P B₀ n X hd
  occupied := Recorder.readout D T₀ A P n X hd H h
  failure := (Recorder.failure D T₀ A P B₀ n X hd H h).trans bound
  event := Recorder.event D T₀ A P n X hd S.reader h
  online := fun δ a => Recorder.decoded_online D T₀ A P B₀ n X hd S.reader h δ a
  full := Recorder.decoded_full D T₀ A P B₀ n X hd S.reader h
  statistics := fun g => ⟨Recorder.decoded_real D T₀ A P B₀ n X hd S.reader g h,
    Recorder.decoded_simulated D T₀ A P B₀ n X hd S.reader g,
    (Recorder.decoded_le D T₀ A P B₀ n X hd S.reader g).trans bound⟩
  post := fun _ _ => (Channel.traceDistance_mapViews_le _ _).trans bound

def Secure : Prop :=
  ∀ (A : Subject) c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      ∀ hd : 2^Nat.clog 2 X.privateDim = X.privateDim,
        Accurate D S A P n X hd (ε n)

theorem secure (records : ∀ A, Recorder.Correct (S.record A) A P)
    (graph : GraphBound P S.circuit) : Secure D S P := by
  intro V c k
  obtain ⟨ε,small,bound⟩ := GraphBound.returned D graph (S.record V).verifier c k
  refine ⟨ε,small,?_⟩
  intro m Y len fit
  exact accurate D S V P m Y fit (records V)
    (bound V m Y len (Recorder.bank D (S.record V) m Y.statement Y.privateDim).blank _)

end
end OwfCommit.TranscriptCircuit.Simulator
