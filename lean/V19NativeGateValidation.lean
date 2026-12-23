import V19DeclaredWidthValidator
import V19LiteralPathCircuit

/-! Validate the actual variable-length output, including timeout. The
presence lane prevents zero padding from hiding extra or missing fields. -/
namespace OwfCommit.V19NativeGateValidation

open ClassicalInteraction SimulatorCost V19FiniteGateSet V19GateStream
open V19SharedOpeningProgram (Hardware)
open V19GateStreamPaddingOpening (load)
open V19DeclaredWidthValidator (graph start finish states)
open V19LiteralPathCircuitSemantics (listPresent listData)
open V19OpeningControlledGate (Word)

abbrev qubits (m lower : ℕ) := V19LiteralPathCircuit.qubits (m := m) (graph m lower)

def word (m lower : ℕ) : Word (qubits m lower) := V19LiteralPathCircuit.compile (graph m lower) (start m) finish

def accepts (m lower : ℕ) (raw : Message) := V19LiteralPathCircuit.accepts (graph m lower) (start m)
  finish (listPresent m raw) (listData m raw)

theorem accepts_iff {m lower : ℕ} {raw : Message} (fits : raw.length ≤ m) :
    accepts m lower raw = true ↔ ∃ b : Block, V19GateStream.decode raw = some b ∧ lower ≤ b.qubits ∧ b.qubits ≤ m := by
  rw [accepts,V19LiteralPathCircuit.accepts_raw_iff _ (fun e h => (V19DeclaredWidthValidator.labels h).1) _ _ raw fits]
  constructor
  · rintro ⟨v,hv,path⟩
    obtain ⟨q,rfl⟩ : ∃ q, v = V19DeclaredWidthValidator.tag q 4 := by simpa [finish] using hv
    obtain ⟨low,b,hb,eq⟩ := V19DeclaredWidthValidator.accepted_iff.mp path
    exact ⟨b,hb,eq ▸ low,eq ▸ Nat.le_of_lt_succ q.isLt⟩
  · rintro ⟨b,ok,lo,hi⟩
    let q : Fin (m+1) := ⟨b.qubits,by omega⟩
    exact ⟨V19DeclaredWidthValidator.tag q 4,by simpa [finish] using
      (show ∃ r, V19DeclaredWidthValidator.tag q 4 = V19DeclaredWidthValidator.tag r 4 from ⟨q,rfl⟩),
      V19DeclaredWidthValidator.accepted_iff.mpr ⟨lo,b,ok,rfl⟩⟩

def output (H : Hardware) (n : ℕ) (query : Message) :=
  ((H.gates.run n query).map V19UniformWordMachine.Result.output).getD []

theorem output_fits (H : Hardware) (n : ℕ) (query : Message) : (output H n query).length ≤ H.gates.fuel n := by
  cases h : H.gates.run n query with
  | none => simp [output,h]
  | some out => simpa only [output,h,Option.map_some,Option.getD_some] using
      (H.gates.run_bounds h).1.trans (H.gates.run_bounds h).2

theorem native (H : Hardware) (n d : ℕ) (query : Message) (dim : 2^Nat.clog 2 d = d) :
    accepts (H.gates.fuel n) (Nat.clog 2 d) (output H n query) = (load H n d query).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff (output_fits H n query),Option.isSome_iff_exists,V19ValidatedAdaptiveWord.load_iff_path]
  cases ran : H.gates.run n query with
  | none =>
    simp [output,ran,show V19GateStream.decode [] = none by rfl]
  | some out =>
    simp only [output,ran,Option.map_some,Option.getD_some,Option.some.injEq]
    constructor
    · rintro ⟨b,ok,lo,hi⟩
      exact ⟨out,b.qubits,rfl,dim,lo,hi,V19LiteralBlockValidator.path_iff.mpr ⟨b,ok,rfl⟩⟩
    · rintro ⟨_,q,rfl,_,lo,hi,path⟩
      obtain ⟨b,ok,rfl⟩ := V19LiteralBlockValidator.path_iff.mp path
      exact ⟨b,ok,lo,hi⟩

/-- A public memory dimension that the native loader cannot represent
selects the empty graph, regardless of the machine's output bytes. -/
def minimum (m d : ℕ) := if 2^Nat.clog 2 d = d then Nat.clog 2 d else m+1

theorem native_all_dimensions (H : Hardware) (n d : ℕ) (query : Message) :
    let m := H.gates.fuel n
    accepts m (minimum m d) (output H n query) = (load H n d query).isSome := by
  dsimp only
  by_cases dim : 2^Nat.clog 2 d = d
  · simpa only [minimum,ite_eq_left dim] using native H n d query dim
  · rw [minimum,ite_eq_right dim,V19GateStreamPaddingOpening.load_bad_dimension H n d query dim]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_,_,lo,hi⟩ := (accepts_iff (output_fits H n query)).mp h
    omega

private theorem actualWidth {input : Message} {b : Block} (decoded : V19GateStream.decode input = some b) :
    b.qubits ≤ input.length := by
  have h := V19GateStream.decode_size decoded
  unfold Block.size at h
  omega

/-- The chronological result bank may have spare capacity beyond the
gate-table clock. Its padding never changes the native decision. -/
theorem native_at (H : Hardware) (n d m : ℕ) (query : Message)
    (room : (output H n query).length ≤ m) :
    accepts m (minimum m d) (output H n query) = (load H n d query).isSome := by
  rw [← native_all_dimensions H n d query]
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff room,accepts_iff (output_fits H n query)]
  by_cases dim : 2^Nat.clog 2 d = d
  · simp only [minimum,ite_eq_left dim]
    exact ⟨fun ⟨b,h,lo,_⟩ => ⟨b,h,lo,(actualWidth h).trans (output_fits H n query)⟩,
      fun ⟨b,h,lo,_⟩ => ⟨b,h,lo,(actualWidth h).trans room⟩⟩
  · simp only [minimum,ite_eq_right dim]
    constructor <;> rintro ⟨_,_,lo,hi⟩ <;> omega

def registers (m lower : ℕ) (raw : Message) (z : Bits 1) : Bits (qubits m lower) :=
  V19LiteralPathCircuit.registers (graph m lower) (listPresent m raw) (listData m raw) z

noncomputable section

theorem entry (m lower : ℕ) (raw : Message) (z : Bits 1) (a : Bits (qubits m lower)) :
    run (word m lower) (basis _ a) (basis _ (registers m lower raw z)) =
      if a = registers m lower raw (fun j => xor (z j) (accepts m lower raw)) then 1 else 0 :=
  V19LiteralPathCircuit.run_entry _ _ _ _ _ _ _

theorem native_entry (H : Hardware) (n d : ℕ) (query : Message) (dim : 2^Nat.clog 2 d = d)
    (z : Bits 1) (a : Bits (qubits (H.gates.fuel n) (Nat.clog 2 d))) :
    let m := H.gates.fuel n
    let raw := output H n query
    run (word m (Nat.clog 2 d)) (basis _ a) (basis _ (registers m (Nat.clog 2 d) raw z)) =
      if a = registers m (Nat.clog 2 d) raw (fun j => xor (z j) (load H n d query).isSome) then 1 else 0 := by
  dsimp only
  rw [entry,native H n d query dim]

end

def layerBound (m : ℕ) := m+m + ((m+1)*states m +
  ((m+1)*((m+1)*(4+3*(2*(3*m+m*m+m*(m*m))))) + (m+1)*states m))

theorem word_length (m lower : ℕ) :
    let d := layerBound m
    let c := 2*d+(d+1)^3
    (word m lower).length ≤ 2*(c*d+(2*m+1)*(c*(d*2)))+c*2 := by
  have h := V19LiteralPathCircuit.compile_length (m := m) (graph m lower) (start m) finish
  have room : V19LiteralPathCircuit.width m (states m) (graph m lower) ≤ layerBound m := by
    unfold V19LiteralPathCircuit.width V19LiteralPathCircuit.inputWidth layerBound
    gcongr
    exact V19DeclaredWidthValidator.count m lower
  apply h.trans
  dsimp only [V19LiteralPathCircuitCost.gateCoefficient]
  gcongr

end OwfCommit.V19NativeGateValidation
