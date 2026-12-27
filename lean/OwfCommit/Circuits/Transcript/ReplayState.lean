import OwfCommit.Circuits.Transcript.ReplayGraph

/-!
# Joint record sectors and the original private output

Readout uses the processor's actual overflow probe and indexed decoder.
Only occupied sectors require a successful decoding. The budget sums the
processor charges across rounds. It contains no charge for the chosen
external statistic or for implementing the physical interaction.
-/
namespace OwfCommit.TranscriptCircuit
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open VerifiedSimulation SequentialVerifier SequentialSoundness
open TranscriptBridge
open TranscriptBridge.Terminal (Write play packetLimit)
open TranscriptBuffer (Presentation Processor start roundCost encode scanCharge)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {n h d M B L r : ℕ} {A : NativePrograms} {V : A.Verifier}
  {P : BitProtocol} {U : ℕ → ℕ} {G : Graph h} {C : Cycle h}

namespace SlotBank
variable (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor)

def part (c : Fin M) (i : Fin (logSquaredRounds n)) := (H.log B).decode (s.get i c)

theorem history_eq (c : Fin M) :
    s.history H c = (List.finRange _).flatMap (s.part H c) := rfl

/-- All coordinates are read from the observed bank word. In particular,
none of the conclusions needs the execution path as an auxiliary input. -/
structure Readout (c : Fin M) : Prop where
  successful : ∀ i, H.readAll B (s.get i c) = some (s.part H c i)
  recovered : ∀ i, H.execute B (s.part H c i) = s.get i c
  bounded : ∀ i, (encode (s.part H c i)).length ≤ B
  size : (encode (s.history H c)).length ≤ logSquaredRounds n * B
  scan : ((s.history H c).map scanCharge).sum ≤ logSquaredRounds n * B
  cost : (∑ i, H.total B (s.part H c i)) ≤ logSquaredRounds n * H.budget B

end SlotBank

namespace Expansion

variable {s : SlotBank (Fin (logSquaredRounds n)) M B}
  {I : Fin (logSquaredRounds n) → Family Unit d}
  {K : Fin (logSquaredRounds n) → Instrument Unit (d*M)}
  (T : Expansion s I K (List.finRange _))

include T in
theorem state (H : Processor) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn K)).branch () (attach s.blank ρ)
    ClassicalLog σ ∧ ∀ c, sector c c σ ≠ 0 → s.Readout H c := by
  simp only [List.ofFn_eq_map]
  have fresh := s.initial (List.finRange _)
  constructor
  · rw [T.law _ fresh]
    apply classical_sum
    intro p a b ne
    rw [sector_attach,ite_eq_right (fun h => ne (h.1.trans h.2.symm))]
  intro c nz
  obtain ⟨p,rfl⟩ := T.occupied s.blank fresh ρ c nz
  let z := T.result s.blank p
  have cells (i : Fin (logSquaredRounds n)) :
      H.readAll B (s.get i z) = some (s.part H z i) ∧
      H.execute B (s.part H z i) = s.get i z ∧
      (encode (s.part H z i)).length ≤ B := by
    obtain ⟨es,fit,e⟩ := T.slots _ fresh p i (List.mem_finRange _)
    have eq : H.execute B es = s.get i z := (H.execute_eq B _).trans e
    have read : s.part H z i = es := by
      unfold SlotBank.part z
      rw [← e,H.reads B _ fit]
    rw [read]
    exact ⟨eq ▸ ((H.readAll_iff B _ _).mpr ⟨fit,rfl⟩),eq,fit⟩
  have size : (encode (s.history H z)).length ≤ logSquaredRounds n * B := by
    unfold SlotBank.history z
    rw [T.exactRead _ (H.reads B) _ fresh p]
    simpa only [List.length_finRange] using T.size p
  refine ⟨fun i => (cells i).1,fun i => (cells i).2.1,fun i => (cells i).2.2,size,
    (TranscriptBuffer.scan_total _).trans size,?_⟩
  calc
    _ ≤ ∑ _i : Fin (logSquaredRounds n), H.budget B :=
      Finset.sum_le_sum fun i _ => H.total_le (cells i).2.2
    _ = _ := by simp

end Expansion

namespace Replay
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

include guard packets capacity stores calls

theorem state (H : Processor) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn physical)).branch () (attach s.blank ρ)
    ClassicalLog σ ∧ ∀ c, sector c c σ ≠ 0 → s.Readout H c := by
  obtain ⟨T⟩ := expansion S E s w physical valid inside guard packets capacity stores calls
  exact T.state H ρ

theorem marginal (H : Processor) (ρ : JointOperator d r) :
    let σ := (sequence (List.ofFn physical)).branch () (attach s.blank ρ)
    forget σ = (real A V P n h G C d).branch () ρ := by
  let δ : Update 1 := fun _ a => a
  let b : Fin 1 := 0
  have law := (tracks_repeated A V d δ P n h G C valid inside (attach b ρ)).1
  rw [graph S E s w physical valid inside guard packets capacity stores calls H δ b ρ,
    forget_sum,forget_attach] at law
  simp only [forget_attach] at law
  exact law

end Replay
end
end OwfCommit.TranscriptCircuit
