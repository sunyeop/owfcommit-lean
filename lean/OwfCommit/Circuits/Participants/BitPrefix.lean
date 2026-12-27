import OwfCommit.Circuits.Participants.BitPrefixRead
import OwfCommit.Model.SenderMachine

/-!
# A bounded circuit input for each bit-sender request

One table handles all five serialized queries. The actual query and all
appended observation bits are clipped together, after recovering the public
size from the correct field. No bound is imposed on the transcript, control
or suffix. The round bound is used only for send requests.
-/
namespace OwfCommit.CircuitBitPrefix

open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open WordAlgorithmPair (pack)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open NPRowCodec (encodeNat encodeTranscript)
open SenderMachine (Query)
open private OwfCommit.NPRowCodec.natBits OwfCommit.NPRowCodec.natBits_length
  OwfCommit.NPRowCodec.unary from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def BitFrame (c k n : ℕ) (z : Message) : Prop :=
  ∃ w : Message, z = false::false::pack n w ∨ z = true::false::pack n w ∨
    z = true::true::pack n w ∨ z = false::true::true::pack n w ∨
    ∃ j, j < c*(n+1)^k ∧ z = false::true::false::(encodeNat j ++ pack n w)

private theorem address_bits (j : ℕ) :
    ∃ u : Message, u.length = Nat.clog 2 (j+1) ∧ encodeNat j = pack u.length u := by
  refine ⟨OwfCommit.NPRowCodec.natBits (Nat.clog 2 (j+1)) j,
    OwfCommit.NPRowCodec.natBits_length ..,?_⟩
  simp [encodeNat,OwfCommit.NPRowCodec.unary,pack,StackProgramUnary.ones,List.append_assoc]

private theorem payload_eq (n : ℕ) (t : Transcript) (v : Message) :
    OwfCommit.SenderMachine.Query.payload n t v =
      pack n (encodeTranscript t ++ GraphWire.frame v) := by
  simp [OwfCommit.SenderMachine.Query.payload,GateStream.unary,pack,
    StackProgramUnary.ones,List.append_assoc]

namespace BitFrame

variable {c k n j : ℕ} {z : Message}

theorem toFrame (h : BitFrame c k n z) : Frame (c*(n+1)^k) n z := by
  rcases h with ⟨w,rfl | rfl | rfl | rfl | ⟨i,bound,rfl⟩⟩
  · exact ⟨[false,false],w,rfl,.short _ _ rfl⟩
  · exact ⟨[true,false],w,rfl,.short _ _ rfl⟩
  · exact ⟨[true,true],w,rfl,.short _ _ rfl⟩
  · exact ⟨[false,true,true],w,rfl,.prepare⟩
  · obtain ⟨u,width,enc⟩ := address_bits i
    have le : Nat.clog 2 (i+1) ≤ i+1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
    have fit : u.length ≤ c*(n+1)^k := by omega
    rw [enc]
    exact ⟨_,w,rfl,.send u fit⟩

/-- Appending any measured bits preserves the frame, including the round
field and its bound. -/
theorem append (h : BitFrame c k n z) (more : Message) : BitFrame c k n (z ++ more) := by
  obtain ⟨w,e⟩ := h
  refine ⟨w ++ more,?_⟩
  rcases e with rfl | rfl | rfl | rfl | ⟨i,bound,rfl⟩
  · exact Or.inl (by simp [pack,List.append_assoc])
  · exact Or.inr (Or.inl (by simp [pack,List.append_assoc]))
  · exact Or.inr (Or.inr (Or.inl (by simp [pack,List.append_assoc])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [pack,List.append_assoc]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,bound,by simp [pack,List.append_assoc]⟩)))

theorem source (c k n : ℕ) : BitFrame c k n (Query.source n).encode := by
  refine ⟨[],Or.inl ?_⟩
  simp [Query.encode,SharedOpeningProgram.Query.encode,GateStream.unary,
    pack,StackProgramUnary.ones]

theorem send (bound : j < c*(n+1)^k) (t : Transcript) (v : Message) :
    BitFrame c k n (Query.send n j t v).encode := by
  refine ⟨encodeTranscript t ++ GraphWire.frame v,Or.inr (Or.inr (Or.inr (Or.inr ⟨j,bound,?_⟩)))⟩
  rw [Query.encode,payload_eq]

theorem prepare (c k n : ℕ) (t : Transcript) (v : Message) :
    BitFrame c k n (Query.prepare n t v).encode := by
  refine ⟨encodeTranscript t ++ GraphWire.frame v,Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  rw [Query.encode,payload_eq]

theorem read (c k n : ℕ) (t : Transcript) (v : Message) :
    BitFrame c k n (Query.read n t v).encode := by
  refine ⟨encodeTranscript t ++ GraphWire.frame v,Or.inr (Or.inl ?_)⟩
  rw [Query.encode,payload_eq]

theorem label (c k n : ℕ) (t : Transcript) (v : Message) :
    BitFrame c k n (Query.label n t v).encode := by
  refine ⟨encodeTranscript t ++ GraphWire.frame v,Or.inr (Or.inr (Or.inl ?_))⟩
  rw [Query.encode,payload_eq]

end BitFrame

/-- The bound on the send index may come from any polynomial round cap.
The input limit is generated separately and is allowed to be zero. -/
theorem compile (c k : ℕ) {limit : ℕ → ℕ}
    (generate : Computes id (digits id) (digits limit)) (f : ℕ → Message → Message)
    (body : ∃ M : Machine, ∀ n (w : Message), w.length ≤ limit n →
      Outputs M n (pack n w) (f n w)) :
    ∃ M : Machine, ∀ n z, BitFrame c k n z → Outputs M n z (f n (z.take (limit n))) := by
  obtain ⟨M,run⟩ := compile_width (width := fun n => c*(n+1)^k)
    ⟨c,k,fun _ => le_rfl⟩ generate f body
  exact ⟨M,fun n z h => run n z h.toFrame⟩

end OwfCommit.CircuitBitPrefix
