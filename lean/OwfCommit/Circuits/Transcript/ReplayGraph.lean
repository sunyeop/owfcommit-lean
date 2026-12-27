import OwfCommit.Circuits.Transcript.ReplayTerminal
import OwfCommit.Circuits.Transcript.ReplayExpansion
import OwfCommit.Transcripts.Simulation.TerminalCapacity

/-!
# Repeated sampled graph interaction with separate record slots

The only requirement on the physical implementation of one round is its
action on a classical bank whose current slot is empty. The previous
contents may be correlated with the private state and the reference.
-/
namespace OwfCommit.TranscriptCircuit
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open VerifiedSimulation SequentialVerifier SequentialSoundness
open TranscriptBridge
open TranscriptBridge.Terminal (Write Agrees Final play packetLimit)
open TranscriptBuffer (Presentation Processor Register start update roundCost Reads Within)
open AdaptiveVerifierQuery (Query)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
noncomputable section
set_option maxHeartbeats 640000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {n h d m M B L r : ℕ} {A : NativePrograms} {V : A.Verifier}
  {P : BitProtocol} {U : ℕ → ℕ} {G : Graph h} {C : Cycle h}

def SlotBank.history (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor) :=
  s.collect (H.log B).decode (List.finRange _)

namespace Replay

def rounds (A : NativePrograms) (V : A.Verifier) (P : BitProtocol)
    (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ)
    (i : Fin (logSquaredRounds n)) : Family Unit d :=
  fun m δ => SampledHonest.realRound (programs A) (observed A V d δ) P n h G C (d*m) i

variable (S : Presentation A V) (E : Protocol P)
  (s : SlotBank (Fin (logSquaredRounds n)) M B) (w : Fin (logSquaredRounds n) → Write M)
  (physical : Fin (logSquaredRounds n) → Instrument Unit (d*M))
  (valid : IsCycle C) (inside : Contains G C) (guard : Guard P n (U n))
  (packets : ∀ i, packetLimit S E U ⟨n,h,G,d,i⟩ ≤ L)
  (capacity : ∀ i, roundCost E S U ⟨n,h,G,d,i⟩ ≤ B)
  (stores : ∀ i, Stores s i L (w i))
  (calls : ∀ i a, s.get i a = start B → ∀ r (ρ : JointOperator d r),
    (play S P (w i) n h G C d valid inside i).branch () (attach a ρ) =
      (physical i).branch () (attach a ρ))

include guard packets stores in
theorem single (i : Fin (logSquaredRounds n)) (a : Fin M) (fresh : s.get i a = start B) :
    Agrees (rounds A V P n h G C d i M (s.track i))
      (play S P (w i) n h G C d valid inside i) () a a := by
  let J : Round := ⟨n,h,G,d,i⟩
  have ok : ∀ q : Query, Final q → q.encode.length ≤ L →
      w i q.encode a = feed (s.track i) a (Terminal.read q) := by
    intro q final len
    rw [stores i q final len a fresh,s.tracked,fresh]
  unfold rounds SampledHonest.realRound
  rw [dite_eq_left ⟨valid,inside⟩,observed_round]
  have eq : A.round V P n h G d i = (S.atRound J).wire P J := S.wire P J
  rw [eq]
  exact AtInput.covered (s.track i) (w i) (S.atRound J) J a E guard (packets i) ok C valid inside

include guard packets capacity stores calls in
theorem expansion :
    Nonempty (Expansion s (rounds A V P n h G C d) physical (List.finRange _)) := by
  refine expand _ _ _ ?_ ?_ _ (List.nodup_finRange _)
  · intro i
    exact (TranscriptBuffer.one_round E S (U := U) ⟨n,h,G,d,i⟩ guard C valid inside).mono
      (capacity i)
  · intro i a fresh k ρ
    exact (single S E s w valid inside guard packets stores i a fresh k ρ).trans
      (calls i a fresh k ρ)

include guard packets capacity stores calls in
/-- The bank state is independent of the observer chosen at readout.
The equality includes the private output and the entire reference. -/
theorem graph (H : Processor) (δ : Update m) (b : Fin m) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn physical)).branch () (attach s.blank ρ)
    (real (programs A) (observed A V d δ) P n h G C (d*m)).branch () (attach b ρ) =
      ∑ c : Fin M, attach (feed δ b (s.history H c)) (sector c c σ) := by
  obtain ⟨T⟩ := expansion S E s w physical valid inside guard packets capacity stores calls
  simp only [real,List.ofFn_eq_map]
  exact T.replay (H.reads B) s.blank (s.initial _) δ b ρ

include guard packets capacity stores in
theorem terminal (H : Processor) (δ : Update m) (b : Fin m) (ρ : JointOperator d r) :
    let K := fun i => play S P (w i) n h G C d valid inside i
    let σ := (sequence (List.ofFn K)).branch () (attach s.blank ρ)
    (real (programs A) (observed A V d δ) P n h G C (d*m)).branch () (attach b ρ) =
      ∑ c : Fin M, attach (feed δ b (s.history H c)) (sector c c σ) :=
  graph S E s w (fun i => play S P (w i) n h G C d valid inside i)
    valid inside guard packets capacity stores (fun _ _ _ _ _ => rfl) H δ b ρ

end Replay
end
end OwfCommit.TranscriptCircuit
