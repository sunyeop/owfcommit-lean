import OwfCommit.Circuits.Gates.GateStreamPadding

/-! Successful validation consumes exactly the canonical serialization of
the three instruction lists at the declared register width. -/
namespace OwfCommit.CanonicalGateStream

open GateStream

theorem encode_of_decode {input : List Bool} {b : Block} (h : GateStream.decode input = some b) :
    input = encode b := by
  obtain ⟨r,parsed,valid⟩ := GateStreamPadding.parsed_of_decode h
  rw [encode,GateStreamPadding.raw_of_validate valid]
  exact (GateStreamPaddingBytecode.encodeRaw_of_decodeRaw parsed).symm

theorem decode_iff {input : List Bool} {b : Block} : GateStream.decode input = some b ↔ input = encode b :=
  ⟨encode_of_decode,fun h => h ▸ decode_encode b⟩

end OwfCommit.CanonicalGateStream
