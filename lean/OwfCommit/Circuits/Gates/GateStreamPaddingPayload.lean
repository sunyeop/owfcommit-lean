import OwfCommit.Circuits.Gates.GateStreamPaddingOpening

/-! A receiver that executes serialized instructions can replace the public
width header while passing through the original instruction bytes verbatim. -/
namespace OwfCommit.GateStreamPadding

open GateStream GateStreamPaddingModes
open GateStreamPaddingBytecode (encodeRaw_of_decodeRaw)

/-- Update the width prefix of the received bytes without re-encoding instructions. -/
def widenedBytes (q : ℕ) (input : List Bool) : Option (List Bool) := do
  let b ← GateStream.decode input
  if b.qubits ≤ q then some (unary q ++ input.drop (b.qubits+1)) else none

theorem widenedBytes_of_decode {input : List Bool} {b : Block} {q : ℕ}
    (ok : GateStream.decode input = some b) (fit : b.qubits ≤ q) :
    widenedBytes q input = some (GateStream.encode (padBlock b (q-b.qubits))) := by
  obtain ⟨r,raw,valid⟩ := parsed_of_decode ok
  have bytes : input = encodeRaw b.raw := by rw [raw_of_validate valid]; exact (encodeRaw_of_decodeRaw raw).symm
  have tail : input.drop (b.qubits+1) =
      encodeWord b.raw.forward ++ encodeWord b.raw.matchPhase ++ encodeWord b.raw.zeroPhase := by
    rw [bytes]
    have len : (unary b.raw.qubits).length = b.qubits+1 := by simp [unary,Block.raw]
    simp only [encodeRaw,List.append_assoc]
    rw [← len,List.drop_left]
  change (GateStream.decode input).bind (fun b =>
    if b.qubits ≤ q then some (unary q ++ input.drop (b.qubits+1)) else none) = _
  rw [ok,Option.bind_some,ite_eq_left fit,tail,GateStream.encode,raw_padBlock]
  simp only [encodeRaw,Nat.add_sub_of_le fit,List.append_assoc]

theorem loadAt_decode_widened (q : ℕ) (input : List Bool) :
    (widenedBytes q input).bind GateStream.decode = loadAt q input := by
  cases original : GateStream.decode input with
  | none => simp [widenedBytes,original,loadAt_reject q original]
  | some b =>
    by_cases fit : b.qubits ≤ q
    · rw [widenedBytes_of_decode original fit,Option.bind_some,GateStream.decode_encode,loadAt_of_decode original fit]
    · simp [widenedBytes,original,fit,loadAt_tooWide original (Nat.lt_of_not_ge fit)]

section Opening

open SharedOpening (Word)
open SharedOpeningProgram (Hardware Query)
open GateStreamPaddingOpening (load Loaded adaptivePhysicalAt)
open private OwfCommit.SharedOpeningProgram.noGate from OwfCommit.Model.SharedOpeningProgram

/-- The actual gate transducer's received command bytes for an adaptive call.
The observer input and native environment are the ones chosen before widening. -/
def adaptiveBytesAt (H : Hardware) (n d common : ℕ) (query : Query) :
    (Word d d × List Bool) × Option (List Bool) :=
  match load H n d query.encode with
  | none => ((OwfCommit.SharedOpeningProgram.noGate d,[false]),none)
  | some accepted => ((accepted.word,true::query.encode),widenedBytes common accepted.result.output)

theorem adaptiveBytesAt_decode (H : Hardware) (n d common : ℕ) (query : Query) :
    let received := adaptiveBytesAt H n d common query
    (received.1,received.2.bind GateStream.decode) = adaptivePhysicalAt H n d common query := by
  cases h : load H n d query.encode <;>
    simp [adaptiveBytesAt,adaptivePhysicalAt,h,loadAt_decode_widened]

theorem adaptiveBytesAt_loaded (H : Hardware) (n d common : ℕ) (query : Query) {L : Loaded d}
    (loaded : load H n d query.encode = some L) (fit : L.block.qubits ≤ common) :
    adaptiveBytesAt H n d common query = ((L.word,true::query.encode),
      some (unary common ++ L.result.output.drop (L.block.qubits+1))) := by
  have decoded := (GateStreamPaddingOpening.load_some H n d query.encode loaded).2
  simp [adaptiveBytesAt,loaded,widenedBytes,decoded,fit]

theorem adaptiveBytesAt_fallback (H : Hardware) (n d common : ℕ) (query : Query)
    (failed : SharedOpeningProgram.adaptive H n d query.encode = none) :
    adaptiveBytesAt H n d common query = ((OwfCommit.SharedOpeningProgram.noGate d,[false]),none) := by
  simp [adaptiveBytesAt,(GateStreamPaddingOpening.load_none_iff H n d query.encode).mpr failed]

end Opening

end OwfCommit.GateStreamPadding
