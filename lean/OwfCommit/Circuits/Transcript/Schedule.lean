import OwfCommit.Circuits.Transcript.FromDevice
import OwfCommit.Circuits.Transcript.Replay
import OwfCommit.Circuits.Transcript.ActionRound
import OwfCommit.Circuits.Transcript.Slots
import OwfCommit.Circuits.Transcript.LiftingBase
import OwfCommit.Transcripts.Simulation.TerminalPublic

/-!
# A single verifier that retains the complete chronological record

The device and the polynomial are chosen before any graph, witness or
private state. Their common capacity bounds both an incoming terminal
packet and the encoded events of one round. The width uses the original
public size. Neither the width nor its recovery uses the reference.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction HamiltonianProtocol
open FrontierCircuit (Device)
open AdaptiveVerifier (Family)
open TranscriptBridge.Terminal (Writer Write packet_poly packetLimit)
open TranscriptBuffer (Processor roundCost round_poly)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth (Poly)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)
open ProtocolConstructionEndpoint (protocol)
open CircuitOracle (addBits)
open VerifierSimulation (TrueInput)
open GuessCircuitCost (Round)
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3200

def roomAt (c k n : ℕ) (Y : TrueInput) :=
  capacity c k (SimulatorCost.size n Y.vertices Y.privateDim)

def Captures (P : BitProtocol) (A : Subject) (B : Device) (c k : ℕ) : Prop :=
  ∀ (H : Processor) (n : ℕ) (Y : TrueInput), 2^Nat.clog 2 Y.privateDim = Y.privateDim →
    let s := slots (roomAt c k n Y) n
    let Z := widened Y s.blank
    Replay.Recorded A s H Y P ((graphReal P B n Z).branch () Z.initial)

variable {P : BitProtocol} {U : ℕ → ℕ} (E : Protocol P) (A : Subject)

theorem choose_room (p : Poly id U) :
    ∃ c k, ∀ J : Round,
      packetLimit (Device.presentation A.target) E U J ≤ capacity c k J.size ∧
      roundCost E (Device.presentation A.target) U J ≤ capacity c k J.size := by
  obtain ⟨c,k,h⟩ := (packet_poly (Device.presentation A.target) E p).add
    (round_poly E (Device.presentation A.target) p)
  exact ⟨c,k,fun J => ⟨(Nat.le_add_right _ _).trans (h J),(Nat.le_add_left _ _).trans (h J)⟩⟩

theorem from_installed (W : Writer) (guard : ∀ n, Guard P n (U n))
    (E : Protocol P) (B : Device) (a t c k : ℕ)
    (room : ∀ J : Round, packetLimit (Device.presentation A.target) E U J ≤ capacity a t J.size ∧
      roundCost E (Device.presentation A.target) U J ≤ capacity a t J.size)
    (fit : ∀ n, capacity a t n ≤ capacity c k n)
    (h : ∀ J : Round, 2^Nat.clog 2 J.d = J.d →
        Records A.target B J (bankWidth c k J.n J.size)
          (fun z => addBits (mask W (capacity c k J.size) J.n J.i z)) (capacity a t J.size)) :
    Captures P A B c k := by
  intro H n Y dim s Z
  let J (i : Fin (logSquaredRounds n)) : Round := ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩
  let L := roomAt a t n Y
  let R := roomAt c k n Y
  let w (i : Fin (logSquaredRounds n)) : Write (2^((n+1)^2*(R+2))) :=
    fun z => addBits (mask W R n i z)
  let phys := SampledHonest.realRound Device.programs B P n Y.vertices Y.graph Y.witness Z.privateDim
  have stores (i : Fin (logSquaredRounds n)) : Stores s i L (w i) := by
    intro q final len
    exact stores_slots W R n i q final (len.trans (fit _))
  refine Replay.recorded A E s H Y (U := U) (L := L) w phys (guard n)
    (fun i => (room (J i)).1) (fun i => (room (J i)).2.trans (fit _)) stores ?_
  intro i b _
  exact logged_round A.target B P (J i) _ (w i) E (U n) L (guard n) (room (J i)).1
    (h (J i) dim) Y.witness Y.validCycle Y.containsCycle b

/-- The original no-work interface can also be instrumented directly,
leaving the guard polynomial unchanged. -/
theorem direct (V : Family) (W : Writer) (p : Poly id U) (guard : ∀ n, Guard P n (U n))
    (E : Protocol P) : ∃ (B : Device) (c k : ℕ), Captures P (.adaptive V) B c k := by
  obtain ⟨c,k,room⟩ := choose_room E (.adaptive V) p
  obtain ⟨B,h⟩ := install V W c k
  exact ⟨B,c,k,from_installed (.adaptive V) W guard E B c k c k room (fun _ => le_rfl) h⟩

theorem capture (W : Writer) (p : Poly id U) (guard : ∀ n, Guard P n (U n))
    (E : Protocol P) : ∃ (B : Device) (c k : ℕ), Captures P A B c k := by
  obtain ⟨a,t,room⟩ := choose_room E A p
  obtain ⟨B,c,k,fit,h⟩ := install_device A.target W a t
  exact ⟨B,c,k,from_installed A W guard E B a t c k room fit h⟩

theorem captures {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    ∃ (B : Device) (c k : ℕ), Captures (protocol hf) A B c k := by
  obtain ⟨W⟩ := TranscriptBridge.Terminal.writer
  obtain ⟨U,p,guard⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  exact capture A W p guard
    (HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code)

end
end OwfCommit.TranscriptCircuit
