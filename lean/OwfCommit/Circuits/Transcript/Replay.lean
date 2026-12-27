import OwfCommit.Circuits.Transcript.ReplayAdaptive
import OwfCommit.Circuits.Transcript.ReplaySource

/-!
# Complete record of the adaptive graph experiment

A single joint state has the original private marginal, is classical
on the bank, admits bounded chronological decoding on every occupied
sector, and determines every finite external statistic. All assertions
refer to the real experiment. The physical rounds enter only through
their behavior on inputs whose current slot is empty.
-/
namespace OwfCommit.TranscriptCircuit.Replay
open ClassicalInteraction VerifiedSimulation VerifierSimulation
open SequentialVerifier SequentialSoundness
open TranscriptBridge
open TranscriptBridge.Terminal (Write play packetLimit)
open TranscriptBuffer (Processor start roundCost)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open FrontierCircuit (Device)
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {n M B L : ℕ} {P : BitProtocol} {U : ℕ → ℕ}
  (A : Subject) (E : Protocol P)
  (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor) (Y : TrueInput)


structure Recorded (P : BitProtocol)
    (σ : JointOperator (Y.privateDim*M) Y.referenceDim) : Prop where
  classical : ClassicalLog σ
  valid : ∀ c, sector c c σ ≠ 0 → s.Readout H c
  marginal : forget σ =
    (real A.system A.verifier P n Y.vertices Y.graph Y.witness Y.privateDim).branch () Y.initial
  replay : ∀ {k} (δ : Update k) (b : Fin k), output A.system A.verifier P n Y δ b =
    ∑ c : Fin M, attach (feed δ b (s.history H c)) (sector c c σ)

theorem recorded (w : Fin (logSquaredRounds n) → Write M)
    (physical : Fin (logSquaredRounds n) → Instrument Unit (Y.privateDim*M))
    (guard : Guard P n (U n))
    (packets : ∀ i, packetLimit (Device.presentation A.target) E U
      ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩ ≤ L)
    (capacity : ∀ i, roundCost E (Device.presentation A.target) U
      ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩ ≤ B)
    (stores : ∀ i, Stores s i L (w i))
    (calls : ∀ i a, s.get i a = start B → ∀ r (ρ : JointOperator Y.privateDim r),
      (play (Device.presentation A.target) P (w i) n Y.vertices Y.graph Y.witness Y.privateDim
        Y.validCycle Y.containsCycle i).branch () (attach a ρ) =
        (physical i).branch () (attach a ρ)) :
    Recorded A s H Y P
      ((sequence (List.ofFn physical)).branch () (attach s.blank Y.initial)) := by
  obtain ⟨cl,ok⟩ := state (Device.presentation A.target) E s w physical Y.validCycle
    Y.containsCycle guard packets capacity stores calls H Y.initial
  exact ⟨cl,ok,adaptive_marginal A E s w physical Y.validCycle Y.containsCycle
    guard packets capacity stores calls H Y.initial,
    fun {_} δ b => adaptive A E s w physical Y.validCycle Y.containsCycle
      guard packets capacity stores calls H δ b Y.initial⟩

end
end OwfCommit.TranscriptCircuit.Replay
