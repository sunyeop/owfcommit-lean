import V19GateStreamPadding

/-! Successful validation consumes exactly the canonical serialization of
the three instruction lists at the declared register width. -/
namespace OwfCommit.V19CanonicalGateStream

open V19GateStream

theorem encode_of_decode {input : List Bool} {b : Block} (h : V19GateStream.decode input = some b) :
    input = encode b := by
  obtain ⟨r,parsed,valid⟩ := V19GateStreamPadding.parsed_of_decode h
  rw [encode,V19GateStreamPadding.raw_of_validate valid]
  exact (V19GateStreamPaddingBytecode.encodeRaw_of_decodeRaw parsed).symm

theorem decode_iff {input : List Bool} {b : Block} : V19GateStream.decode input = some b ↔ input = encode b :=
  ⟨encode_of_decode,fun h => h ▸ decode_encode b⟩

end OwfCommit.V19CanonicalGateStream
