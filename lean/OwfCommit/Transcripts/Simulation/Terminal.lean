import OwfCommit.Transcripts.Simulation.TerminalPublic
import OwfCommit.Transcripts.Simulation.TerminalJoint
import OwfCommit.Circuits.Interactions.ContinuationWatchSource

/-!
# Recording an adaptive verifier's messages from terminal queries

The writer reads the compiled device's ordinary delivery or abort query
at the end of each round. This suffices to reproduce the real observer's
record even when the verifier retained no messages. The writer reuses one
NAND layout across rounds. The polynomial bound here concerns the real
recording and readout operations. The statistical simulator for a complete
external log has a separate finite-dimensional construction.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open CompiledViews (withReference)
open FrontierCircuit (Device)
open TranscriptBuffer (Processor Register publicSize)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth (Poly)
open UniformWordMachine (Machine)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false

variable {K R} {D : WitnessPreservingReduction K R}
  {A : AdaptiveVerifier.Family} {P : BitProtocol} {E : Protocol P} {U : ℕ → ℕ}
  {W : Writer} {H : Processor} {n B : ℕ} {X : TrueSample R}
  (proof : Complete (Device.presentation A.target) E D W H n X B U)

local notation "A₀" => AdaptiveVerifier.programs
local notation "σ" => state (Device.presentation A.target) P (W.step B B) n D X
  (TranscriptBuffer.start B)

include proof in
/-- Even the input observer may be correlated with private memory
and the reference. The equality includes the whole sampled sequence,
before removing the temporary source statement. -/
theorem adaptive_channel (guard : RoundScheduleTraffic.Guard P n (U n)) :
    let Y := lifted D Device.programs A.target n X
    CircuitModel.SameChannel
      (real (programs A₀) (observed A₀ A Y.privateDim (TranscriptBuffer.update B))
        P n Y.vertices Y.graph Y.witness (Y.privateDim * 2^(B+2)))
      (run (Device.presentation A.target) P (W.step B B) n Y.vertices Y.graph
        Y.witness Y.privateDim Y.validCycle Y.containsCycle) := by
  intro Y r ρ
  exact (AdaptiveVerifier.Watch.repeated A P n Y.vertices Y.graph Y.witness
    Y.privateDim (TranscriptBuffer.update B) ρ).trans
      (Joint.fixed P (Device.presentation A.target) E W n Y.vertices Y.graph Y.witness
        Y.privateDim Y.validCycle Y.containsCycle B guard proof.packets ρ)

include proof in
/-- With any initial classical buffer value, recording at terminal queries
reproduces the adaptive source's joint real output after removing the
temporary statement register. -/
theorem adaptive_result (a : Register B) :
    sourceReal D A₀ A P n X (TranscriptBuffer.update B) a =
      state (Device.presentation A.target) P (W.step B B) n D X a :=
  (AdaptiveVerifier.Watch.source D A P n X _ a).trans (proof.result a)

include proof in
/-- Decode each occupied buffer sector and replay any deterministic
finite-state update. The sum retains the correlations of the resulting
statistic with private memory and the reference. -/
theorem adaptive_replay {m : ℕ} (δ : Update m) (a : Fin m) :
    sourceReal D A₀ A P n X δ a =
      ∑ b : Register B, attach (feed δ a ((H.log B).decode b)) (sector b b σ) :=
  (AdaptiveVerifier.Watch.source D A P n X δ a).trans (proof.replay δ a)

include proof in
/-- A local relabeling of the terminal buffer recovers the complete real
transcript and its joint state with the verifier and reference. -/
theorem adaptive_full :
    let L := logFor A₀ A P n D X
    let f (b : Register B) := feed L.update L.initial ((H.log B).decode b)
    (withReference (TranscriptBuffer.relabel X.privateDim f) X.referenceDim).apply
      (jointToOperator σ) = (fullViews A₀ A P n D X).state false := by
  intro L f
  unfold fullViews
  rw [source_real,TranscriptBuffer.relabel_apply,adaptive_replay proof L.update L.initial]

/-- For each adaptive verifier, generate a polynomial recording and
readout schedule that works for every true sample. All finite log updates
can be replayed from the resulting real record, even if private memory
alone cannot predict the log. -/
theorem adaptive {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
    (D : WitnessPreservingReduction K R) (A : AdaptiveVerifier.Family)
    (W : Writer) (H : Processor) :
    ∃ (E : Protocol (protocol hf)) (U : ℕ → ℕ) (c k : ℕ) (M N : Machine),
      Poly id U ∧ (∀ n, Guard (protocol hf) n (U n)) ∧
      W.Generates c k M ∧ H.Generates c k N ∧
      Poly id (fun s => M.fuel s + N.fuel s + W.budget H (TranscriptBuffer.width c k s)) ∧
      ∀ n (X : TrueSample R),
        let B := TranscriptBuffer.width c k (publicSize n X)
        let result := state (Device.presentation A.target) (protocol hf) (W.step B B)
          n D X (TranscriptBuffer.start B)
        Complete (Device.presentation A.target) E D W H n X B U ∧
        ∀ m (δ : Update m) (a : Fin m), sourceReal D A₀ A (protocol hf) n X δ a =
          ∑ b : Register B, attach (feed δ a ((H.log B).decode b)) (sector b b result) := by
  obtain ⟨E,U,p,guard,all⟩ := public_schedule hf D W H
  obtain ⟨c,k,M,N,g,h,cost,ok⟩ := all (Device.presentation A.target)
  exact ⟨E,U,c,k,M,N,p,guard,g,h,cost,fun n X =>
    ⟨ok n X,fun _ => adaptive_replay (A := A) (ok n X)⟩⟩

end
end OwfCommit.TranscriptBridge.Terminal
