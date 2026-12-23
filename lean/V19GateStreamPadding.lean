import V19GateStreamPaddingBytecode
import V19GateStreamPaddingModes

/-! Interpret the original instruction payload in a common physical register
after validating every word at the width declared by the sender. -/
namespace OwfCommit.V19GateStreamPadding

open SimulatorCost V19FiniteGateSet V19GateStream V19CHVStartupWirePadding
open V19GateStreamPaddingBytecode (rawWord_pad rawWord_of_decodeWord)
open V19GateStreamPaddingModes (padBlock blockWord_pad)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Parse the received bits, validate the declared width, and interpret the
same three instruction lists at the public register size. -/
def loadAt (q : ℕ) (input : List Bool) : Option Block := do
  let raw ← decodeRaw input
  let _ ← validate raw
  if raw.qubits ≤ q then validate {raw with qubits := q} else none

theorem parsed_of_decode {input : List Bool} {b : Block} (h : V19GateStream.decode input = some b) :
    ∃ r, decodeRaw input = some r ∧ validate r = some b := Option.bind_eq_some_iff.mp h

theorem raw_of_validate {r : RawBlock} {b : Block} (h : validate r = some b) : b.raw = r := by
  cases r with
  | mk q forward matchPhase zeroPhase =>
    cases hf : forward.mapM (decodeStep q) with
    | none => simp [validate,hf] at h
    | some f =>
      cases hm : matchPhase.mapM (decodeStep q) with
      | none => simp [validate,hf,hm] at h
      | some m =>
        cases hz : zeroPhase.mapM (decodeStep q) with
        | none => simp [validate,hf,hm,hz] at h
        | some z =>
          change (do
            let f ← forward.mapM (decodeStep q)
            let m ← matchPhase.mapM (decodeStep q)
            let z ← zeroPhase.mapM (decodeStep q)
            pure (⟨q,f,m,z⟩ : Block)) = some b at h
          rw [hf,hm,hz] at h
          change some (⟨q,f,m,z⟩ : Block) = some b at h
          have same := Option.some.inj h
          subst b
          simp only [Block.raw,rawWord_of_decodeWord hf,rawWord_of_decodeWord hm,rawWord_of_decodeWord hz]

@[simp] theorem raw_padBlock (b : Block) (s : ℕ) :
    (padBlock b s).raw = {b.raw with qubits := b.qubits+s} := by
  cases b
  simp only [padBlock,Block.raw,rawWord_pad]

private theorem validate_block_raw (b : Block) : validate b.raw = some b := by
  simpa only [V19GateStream.decode,V19GateStream.encode,decodeRaw_encodeRaw,Option.bind_some]
    using V19GateStream.decode_encode b

theorem loadAt_of_decode {input : List Bool} {b : Block} {q : ℕ}
    (ok : V19GateStream.decode input = some b) (fit : b.qubits ≤ q) :
    loadAt q input = some (padBlock b (q-b.qubits)) := by
  obtain ⟨r,raw,valid⟩ := parsed_of_decode ok
  have native := raw_of_validate valid
  have widths : r.qubits = b.qubits := congrArg RawBlock.qubits native.symm
  have padded : {r with qubits := q} = (padBlock b (q-b.qubits)).raw := by
    rw [raw_padBlock, native, Nat.add_sub_of_le fit]
  change (decodeRaw input).bind (fun r => (validate r).bind fun _ =>
    if r.qubits ≤ q then validate {r with qubits := q} else none) = _
  rw [raw,Option.bind_some,valid,Option.bind_some,widths,ite_eq_left fit,padded,validate_block_raw]

theorem loadAt_add {input : List Bool} {b : Block} (ok : V19GateStream.decode input = some b) (s : ℕ) :
    loadAt (b.qubits+s) input = some (padBlock b s) := by
  simpa only [Nat.add_sub_cancel_left] using loadAt_of_decode ok (Nat.le_add_right b.qubits s)

theorem loadAt_reject {input : List Bool} (q : ℕ) (bad : V19GateStream.decode input = none) :
    loadAt q input = none := by
  cases raw : decodeRaw input with
  | none => simp [loadAt,raw]
  | some r =>
    have invalid : validate r = none := by simpa [V19GateStream.decode,raw] using bad
    simp [loadAt,raw,invalid]

theorem loadAt_tooWide {input : List Bool} {b : Block} {q : ℕ}
    (ok : V19GateStream.decode input = some b) (large : q < b.qubits) : loadAt q input = none := by
  obtain ⟨r,raw,valid⟩ := parsed_of_decode ok
  have widths : r.qubits = b.qubits := congrArg RawBlock.qubits (raw_of_validate valid).symm
  simp [loadAt,raw,valid,widths,Nat.not_le_of_lt large]

theorem loadAt_width {input : List Bool} {b : Block} {q : ℕ} (ok : loadAt q input = some b) : b.qubits = q := by
  cases original : V19GateStream.decode input with
  | none => simp [loadAt_reject q original] at ok
  | some native =>
    by_cases fit : native.qubits ≤ q
    · rw [loadAt_of_decode original fit] at ok
      obtain rfl := Option.some.inj ok
      exact Nat.add_sub_of_le fit
    · simp [loadAt_tooWide original (Nat.lt_of_not_ge fit)] at ok

/-- A typed word constructor for consumers with a fixed quantum register. -/
def interpretAt (choose : (b : Block) → List (Step gates (2^b.qubits)))
    (q : ℕ) (input : List Bool) : Option (List (Step gates (2^q))) := do
  let b ← loadAt q input
  if h : b.qubits = q then some (congrArg (fun n : ℕ => 2^n) h ▸ choose b) else none

theorem interpretAt_reject (choose : (b : Block) → List (Step gates (2^b.qubits)))
    (q : ℕ) {input : List Bool} (bad : V19GateStream.decode input = none) :
    interpretAt choose q input = none := by simp [interpretAt,loadAt_reject q bad]

/-- At a common width the only transport is the equality between natural
register sizes. The physical addresses stay unchanged. -/
theorem interpretAt_of_decode {input : List Bool} {b : Block} {q : ℕ}
    (ok : V19GateStream.decode input = some b) (fit : b.qubits ≤ q)
    (choose : (b : Block) → List (Step gates (2^b.qubits))) :
    interpretAt choose q input = some (congrArg (fun n : ℕ => 2^n) (Nat.add_sub_of_le fit) ▸
      choose (padBlock b (q-b.qubits))) := by
  rw [interpretAt,loadAt_of_decode ok fit]
  change (if h : (padBlock b (q-b.qubits)).qubits = q then
    some (congrArg (fun n : ℕ => 2^n) h ▸ choose (padBlock b (q-b.qubits))) else none) = _
  rw [dite_eq_left (show (padBlock b (q-b.qubits)).qubits = q from Nat.add_sub_of_le fit)]

private theorem interpretAt_add {input : List Bool} {b : Block} (ok : V19GateStream.decode input = some b)
    (choose : (b : Block) → List (Step gates (2^b.qubits))) (s : ℕ) :
    interpretAt choose (b.qubits+s) input = some (choose (padBlock b s)) := by
  rw [interpretAt,loadAt_add ok s]
  change (if h : (padBlock b s).qubits = b.qubits+s then
    some (congrArg (fun n : ℕ => 2^n) h ▸ choose (padBlock b s)) else none) = _
  rw [dite_eq_left (show (padBlock b s).qubits = b.qubits+s from rfl)]

theorem interpretAt_forward_add {input : List Bool} {b : Block}
    (ok : V19GateStream.decode input = some b) (s : ℕ) :
    interpretAt Block.forward (b.qubits+s) input = some (padWord s b.forward) :=
  interpretAt_add ok Block.forward s

theorem interpretAt_mode_add {input : List Bool} {b : Block} (ok : V19GateStream.decode input = some b)
    (mode : V19UniformInverter.Mode) (s : ℕ) :
    interpretAt (V19UniformInverter.blockWord mode) (b.qubits+s) input =
      some (padWord s (V19UniformInverter.blockWord mode b)) := by
  rw [interpretAt_add ok,blockWord_pad]

noncomputable section

/-- Exact operator on arbitrary live and spectator states after forward loading. -/
theorem run_forward_add {input : List Bool} {b : Block} (ok : V19GateStream.decode input = some b) (s : ℕ) :
    (interpretAt Block.forward (b.qubits+s) input).map run = some (extendMatrix (run b.forward)) := by
  rw [interpretAt_forward_add ok s,Option.map_some,run_pad]

/-- Exact operator for both the chronological and rewind execution conventions. -/
theorem run_mode_add {input : List Bool} {b : Block} (ok : V19GateStream.decode input = some b)
    (mode : V19UniformInverter.Mode) (s : ℕ) :
    (interpretAt (V19UniformInverter.blockWord mode) (b.qubits+s) input).map run =
      some (extendMatrix (run (V19UniformInverter.blockWord mode b))) := by
  rw [interpretAt_mode_add ok mode s,Option.map_some,run_pad]

private theorem run_transport {w w' : ℕ} (h : w = w') (word : List (Step gates w)) :
    run (h ▸ word : List (Step gates w')) = h ▸ run word := by subst w'; rfl

theorem run_forward {input : List Bool} {b : Block} {q : ℕ}
    (ok : V19GateStream.decode input = some b) (fit : b.qubits ≤ q) :
    (interpretAt Block.forward q input).map run = some (congrArg (fun n : ℕ => 2^n) (Nat.add_sub_of_le fit) ▸
      extendMatrix (s := q-b.qubits) (run b.forward)) := by
  rw [interpretAt_of_decode ok fit,Option.map_some,run_transport]
  simp only [padBlock,run_pad]

theorem run_mode {input : List Bool} {b : Block} {q : ℕ}
    (ok : V19GateStream.decode input = some b) (fit : b.qubits ≤ q) (mode : V19UniformInverter.Mode) :
    (interpretAt (V19UniformInverter.blockWord mode) q input).map run =
      some (congrArg (fun n : ℕ => 2^n) (Nat.add_sub_of_le fit) ▸
        extendMatrix (s := q-b.qubits) (run (V19UniformInverter.blockWord mode b))) := by
  rw [interpretAt_of_decode ok fit,Option.map_some,run_transport,blockWord_pad,run_pad]

end
end OwfCommit.V19GateStreamPadding
