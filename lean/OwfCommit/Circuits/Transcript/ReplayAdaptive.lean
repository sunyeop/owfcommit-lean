import OwfCommit.Circuits.Transcript.Subject
import OwfCommit.Circuits.Transcript.ReplayGraph

/-!
# Returning the actual adaptive verifier's view

The path expansion uses the generated device. The existing continuation
matching theorem applies in the presence of the observer. In particular,
the equality below concerns the original verifier even when it erases
messages or bases replies on intermediate measurement results.
-/
namespace OwfCommit.TranscriptCircuit.Replay
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open VerifiedSimulation SequentialVerifier SequentialSoundness CompiledViews
open TranscriptBridge
open TranscriptBridge.Terminal (Write play packetLimit)
open TranscriptBuffer (Processor start roundCost relabel relabel_apply)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open FrontierCircuit (Device)
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {n h d m M B L r : ℕ} {P : BitProtocol} {U : ℕ → ℕ} {G : Graph h} {C : Cycle h}
  (A : Subject) (E : Protocol P)


variable (s : SlotBank (Fin (logSquaredRounds n)) M B) (w : Fin (logSquaredRounds n) → Write M)
  (physical : Fin (logSquaredRounds n) → Instrument Unit (d*M))
  (valid : IsCycle C) (inside : Contains G C) (guard : Guard P n (U n))
  (packets : ∀ i, packetLimit (Device.presentation A.target) E U ⟨n,h,G,d,i⟩ ≤ L)
  (capacity : ∀ i, roundCost E (Device.presentation A.target) U ⟨n,h,G,d,i⟩ ≤ B)
  (stores : ∀ i, Stores s i L (w i))
  (calls : ∀ i a, s.get i a = start B → ∀ r (ρ : JointOperator d r),
    (play (Device.presentation A.target) P (w i) n h G C d valid inside i).branch () (attach a ρ) =
      (physical i).branch () (attach a ρ))

include guard packets capacity stores calls

theorem adaptive (H : Processor) (δ : Update m) (b : Fin m) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn physical)).branch () (attach s.blank ρ)
    (real (programs A.system) (observed A.system A.verifier d δ) P n h G C (d*m)).branch () (attach b ρ) =
      ∑ c : Fin M, attach (feed δ b (s.history H c)) (sector c c σ) :=
  (Subject.repeated A P n h G C d δ (attach b ρ)).trans
    (graph (Device.presentation A.target) E s w physical valid inside guard packets capacity stores calls H δ b ρ)

/-- Applying a finite classical readout to the physical record reproduces
the joint output of the corresponding external wire observer. -/
theorem adaptive_map (H : Processor) (δ : Update m) (b : Fin m) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn physical)).branch () (attach s.blank ρ)
    let f := fun c => feed δ b (s.history H c)
    (withReference (relabel d f) r).apply (jointToOperator σ) =
      jointToOperator ((real (programs A.system) (observed A.system A.verifier d δ) P n h G C (d*m)).branch ()
        (attach b ρ)) := by
  intro σ f
  rw [relabel_apply,adaptive A E s w physical valid inside guard packets capacity stores calls
    H δ b ρ]

theorem adaptive_marginal (H : Processor) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn physical)).branch () (attach s.blank ρ)
    forget σ = (real A.system A.verifier P n h G C d).branch () ρ := by
  let δ : Update 1 := fun _ a => a
  let b : Fin 1 := 0
  have law := (tracks_repeated A.system A.verifier d δ P n h G C valid inside (attach b ρ)).1
  rw [adaptive A E s w physical valid inside guard packets capacity stores calls H δ b ρ,
    forget_sum,forget_attach] at law
  simp only [forget_attach] at law
  exact law

end
end OwfCommit.TranscriptCircuit.Replay
