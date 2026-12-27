import OwfCommit.Machines.ReversibleTransducer

/-! Bit length of the reversible transducer's actual opcode stream. -/
namespace OwfCommit.ReversibleTransducerStream

open SimulatorCost FiniteGateSet GateStream UniformWordMachine
open ReversibleTransducer (compile qubits opcodeStream block)

open private OwfCommit.GateStream.Opcode.bits from OwfCommit.Circuits.Gates.GateStream

/-- The opcode and direction use four bits, and each of the at most three
unary addresses has length at most the number of qubits. -/
theorem encodeStep_length_le {q : ℕ} (s : Step gates (2^q)) :
    (encodeStep (rawStep s)).length ≤ 4+3*q := by
  obtain ⟨⟨width, dim, g⟩, inverse⟩ := s
  obtain rfl : width = q := Nat.pow_right_injective Nat.one_lt_two dim
  cases g <;> simp only [rawStep, Local.raw, encodeStep, OwfCommit.GateStream.Opcode.bits,
    List.flatMap_cons, List.flatMap_nil, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil] <;> omega

/-- One marker per gate and a single terminating bit frame an actual word. -/
theorem encodeWord_length_le {q : ℕ} (word : List (Step gates (2^q))) :
    (encodeWord (word.map rawStep)).length ≤ 1+(5+3*q)*word.length := by
  induction word with
  | nil => simp [encodeWord]
  | cons s rest ih =>
    simp only [List.map_cons, encodeWord, List.length_cons, List.length_append, Nat.mul_succ]
    have hs := encodeStep_length_le s
    omega

/-- The width prefix uses `q+1` bits and the three gate lists contribute a
terminator each. Only the forward list contains gates in this stream. -/
theorem opcodeStream_length_le (P : Program) (inputWidth fuel : ℕ) :
    (opcodeStream P inputWidth fuel).length ≤
      qubits P inputWidth fuel+4+(5+3*qubits P inputWidth fuel)*(compile P inputWidth fuel).length := by
  have h := encodeWord_length_le (compile P inputWidth fuel)
  simp only [opcodeStream, block, GateStream.encode, encodeRaw, Block.raw, List.map_nil, unary,
    List.length_append, List.length_replicate, encodeWord, List.length_cons, List.length_nil]
  omega

end OwfCommit.ReversibleTransducerStream
