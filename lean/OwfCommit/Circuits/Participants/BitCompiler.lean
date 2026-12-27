import OwfCommit.Circuits.GateLists.NandCompiler
import OwfCommit.Circuits.Participants.BitPrefix
import OwfCommit.Circuits.Participants.BitAgreement

/-!
# An arbitrary uniform NAND controller in the bit game

The extraction of the public parameter goes past a binary round index
on send queries. It uses a polynomial bound only on that index. Neither
the message history nor the reported suffix has to be bounded here.
-/
namespace OwfCommit.CircuitModel.Network

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus number)
open CircuitBitPrefix (BitFrame)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open SharedOpeningProgram (Hardware)
open SenderMachine (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

theorem framed_bit (c k : ℕ) {limit : ℕ → ℕ}
    (generate : Computes id (digits id) (digits limit))
    (f : ℕ → Message → Message) (code : ClassicalMap f)
    (agree : ∀ n w, f n (w.take (limit n)) = f n w) :
    ∃ M : Machine, ∀ n w, BitFrame c k n w → Outputs M n w (f n w) := by
  have size := WordAlgorithmJoin.size (WordAlgorithmJoin.fit.mpr (self _)) generate
  obtain ⟨M,hM⟩ := CircuitBitPrefix.compile c k generate f (code.bounded size)
  exact ⟨M,fun n w hw => (agree n w) ▸ hM n w hw⟩

variable (B : Network)

/-- Only the source request has the two zero tag bits. -/
def bitTag (w : Message) : Message :=
  if w.take 2 = [false,false] then [] else [true]

def bitPacket (n : ℕ) (w : Message) : Message :=
  packet (B.gates.limit n) (bitTag w) (B.gates.value n w)

theorem bit_gate_code (c k : ℕ) :
    ∃ M : Machine, ∀ n w, BitFrame c k n w → Outputs M n w (B.bitPacket n w) := by
  have unary : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  apply framed_bit c k (plus unary B.gates.limit_uniform (number unary 2)) B.bitPacket
  · intro Y r n u w F N W
    have t := WordAlgorithmEqual.words F (WordAlgorithmSlice.take F W (number F 2))
      (WordAlgorithmRelease.literal F [false,false])
    have tag := WordAlgorithmPredicate.iteWord F t (WordAlgorithmRelease.erase F)
      (WordAlgorithmRelease.literal F [true])
    exact packet_computes F (B.gates.limit_computes F N) tag (B.gates.value_computes F N W)
  · intro n w
    have e := B.gates.run_agree n (w := w.take (B.gates.limit n+2)) (v := w)
      (by rw [List.take_take,min_eq_left (by omega : B.gates.limit n ≤ B.gates.limit n + 2)])
    simp only [bitPacket,bitTag,CircuitBoolean.Clock.value,e,List.take_take,
      min_eq_left (by omega : 2 ≤ B.gates.limit n + 2)]

open private OwfCommit.CircuitModel.Network.emitted_bound from OwfCommit.Circuits.Uniform.Network

theorem compile_bit (P : BitProtocol) (rounds : Poly id P.rounds) :
    ∃ M : Hardware, BitAgrees B.denote (machine M) P := by
  obtain ⟨c,k,bound⟩ := rounds
  obtain ⟨G,hg⟩ := B.bit_gate_code c k
  obtain ⟨R,hr⟩ := framed_bit c k B.reader.limit_uniform B.denote.read B.read_map B.read_take
  let M : Hardware := ⟨G,R⟩
  have initial : B.denote.source = (machine M).source := by
    funext n
    let w := (SharedOpeningProgram.Query.source n).encode
    obtain ⟨em,len⟩ := gates_output (M := M) (hg n w (BitFrame.source c k n))
    change boot (B.gates.limit n) (B.output n w) = _
    rw [← boot_machine M n _ (OwfCommit.CircuitModel.Network.emitted_bound M n _),em]
    exact boot_packet _ _ (bitTag w) (by change ([] : Message) ≠ [true]; decide) _ len
  have load (n d : ℕ) (w : Message) (hw : BitFrame c k n w)
      (flag : (bitTag w).take 1 = [true]) :
      B.denote.load n d w = (machine M).load n d w := by
    obtain ⟨em,len⟩ := gates_output (M := M) (hg n w hw)
    change call (B.gates.limit n) d (B.output n w) = _
    rw [← call_machine M n d w _ (OwfCommit.CircuitModel.Network.emitted_bound M n w),em]
    exact call_packet _ _ _ (bitTag w) flag _ len
  have read (n : ℕ) (w : Message) (hw : BitFrame c k n w) :
      B.denote.read n w = (machine M).read n w := (read_output (M := M) (hr n w hw)).symm
  exact ⟨M,initial,
    fun n j t v d hj => load n d _ (BitFrame.send (hj.trans_le (bound n)) t v) rfl,
    fun n j t v u hj => read n _ ((BitFrame.send (hj.trans_le (bound n)) t v).append u),
    fun n t v d => load n d _ (BitFrame.prepare c k n t v) rfl,
    fun n t v d => load n d _ (BitFrame.read c k n t v) rfl,
    fun n t v u => read n _ ((BitFrame.read c k n t v).append u),
    fun n t v u => read n _ ((BitFrame.label c k n t v).append u)⟩

end
end OwfCommit.CircuitModel.Network
