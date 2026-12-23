import V19CHVStartupWirePadding

/-! Padding appends spectator wires without changing the encoded addressed
instructions. The same terminated payload can be interpreted at either width. -/
namespace OwfCommit.V19GateStreamPaddingBytecode

open SimulatorCost V19FiniteGateSet V19GateStream V19CHVStartupWirePadding

open private OwfCommit.V19GateStream.Read.result OwfCommit.V19GateStream.readWord
  OwfCommit.V19GateStream.readWord_encode OwfCommit.V19GateStream.encodeWord_size
  OwfCommit.V19GateStream.validate_word_raw from V19GateStream
open private OwfCommit.V19GateStream.Parser OwfCommit.V19GateStream.Parser.result_bind
  OwfCommit.V19GateStream.Parser.result_pure OwfCommit.V19GateStream.Parser.result_reject
  OwfCommit.V19GateStream.Parser.bit OwfCommit.V19GateStream.Parser.bit_result
  OwfCommit.V19GateStream.Parser.unary OwfCommit.V19GateStream.Opcode
  OwfCommit.V19GateStream.Opcode.bits OwfCommit.V19GateStream.opcode
  OwfCommit.V19GateStream.readOpcode OwfCommit.V19GateStream.operands
  OwfCommit.V19GateStream.readStep OwfCommit.V19GateStream.readBlock from V19GateStream

local notation "readResult" => OwfCommit.V19GateStream.Read.result
local notation "Parser" => OwfCommit.V19GateStream.Parser
local notation "readNat" => OwfCommit.V19GateStream.Parser.unary
local notation "readBit" => OwfCommit.V19GateStream.Parser.bit
local notation "readOpcode" => OwfCommit.V19GateStream.readOpcode
local notation "readStep" => OwfCommit.V19GateStream.readStep
local notation "readWord" => OwfCommit.V19GateStream.readWord
local notation "readBlock" => OwfCommit.V19GateStream.readBlock
local notation "operandParser" => OwfCommit.V19GateStream.operands
local notation "opBits" => OwfCommit.V19GateStream.Opcode.bits

theorem rawStep_pad {q : ℕ} (s : ℕ) (g : Step gates (2^q)) :
    rawStep (padStep s g) = rawStep g :=
  padStep_raw s g

@[simp] theorem encodeStep_pad {q : ℕ} (s : ℕ) (g : Step gates (2^q)) :
    encodeStep (rawStep (padStep s g)) = encodeStep (rawStep g) :=
  congrArg encodeStep (rawStep_pad s g)

@[simp] theorem rawWord_pad {q : ℕ} (s : ℕ) (w : List (Step gates (2^q))) :
    (padWord s w).map rawStep = w.map rawStep := by
  induction w with
  | nil => rfl
  | cons g rest =>
    simp [padWord,List.map_map,padStep_raw]

@[simp] theorem encodeWord_pad {q : ℕ} (s : ℕ) (w : List (Step gates (2^q))) :
    encodeWord ((padWord s w).map rawStep) = encodeWord (w.map rawStep) :=
  congrArg encodeWord (rawWord_pad s w)

/-- Interpretation does not change the opcode, operands, or adjoint bit. -/
theorem rawStep_of_decodeStep {q : ℕ} {raw : RawStep} {g : Step gates (2^q)}
    (parsed : decodeStep q raw = some g) : rawStep g = raw := by
  obtain ⟨cmd,h,rfl⟩ := Option.map_eq_some_iff.mp parsed
  obtain ⟨operand,inv⟩ := raw
  exact congrArg (fun r => (⟨r,inv⟩ : RawStep)) (raw_of_decode h)

theorem decodeStep_pad {q : ℕ} (s : ℕ) {raw : RawStep} {g : Step gates (2^q)}
    (parsed : decodeStep q raw = some g) : decodeStep (q+s) raw = some (padStep s g) := by
  rw [← rawStep_of_decodeStep parsed, ← rawStep_pad s g, decodeStep_rawStep]

theorem rawWord_of_decodeWord {q : ℕ} {raw : List RawStep} {w : List (Step gates (2^q))}
    (parsed : raw.mapM (decodeStep q) = some w) : w.map rawStep = raw := by
  induction raw generalizing w with
  | nil =>
    change some [] = some w at parsed
    cases parsed
    rfl
  | cons head tail ih =>
    cases hg : decodeStep q head with
    | none => simp [List.mapM_cons,hg] at parsed
    | some g =>
      cases ht : tail.mapM (decodeStep q) with
      | none => simp [List.mapM_cons,hg,ht] at parsed
      | some rest =>
        have out : w = g :: rest := by simpa [List.mapM_cons,hg,ht] using parsed.symm
        subst w
        simp only [List.map_cons, rawStep_of_decodeStep hg, ih ht]

theorem decodeWord_pad {q : ℕ} (s : ℕ) {raw : List RawStep} {w : List (Step gates (2^q))}
    (parsed : raw.mapM (decodeStep q) = some w) :
    raw.mapM (decodeStep (q+s)) = some (padWord s w) := by
  rw [← rawWord_of_decodeWord parsed, ← rawWord_pad s w]
  exact OwfCommit.V19GateStream.validate_word_raw (padWord s w)

/-- Parse a terminated gate list without a register-width header. -/
def decodeWordBytes (q : ℕ) (bytes : List Bool) : Option (List (Step gates (2^q))) := do
  let (word, trailing) ←
    OwfCommit.V19GateStream.Read.result (OwfCommit.V19GateStream.readWord bytes.length bytes)
  match trailing with
  | [] => word.mapM (decodeStep q)
  | _ :: _ => none

theorem decodeWordBytes_encode {q : ℕ} (w : List (Step gates (2^q))) :
    decodeWordBytes q (encodeWord (w.map rawStep)) = some w := by
  let raw := w.map rawStep
  have parsed := OwfCommit.V19GateStream.readWord_encode raw [] (encodeWord raw).length
    (OwfCommit.V19GateStream.encodeWord_size raw)
  rw [List.append_nil] at parsed
  unfold decodeWordBytes
  rw [parsed]
  exact OwfCommit.V19GateStream.validate_word_raw w

/-- A successful decode is preserved at the larger width using the exact
original byte payload, including the original list terminator. -/
theorem decodeWordBytes_pad {q : ℕ} (s : ℕ) {bytes : List Bool} {w : List (Step gates (2^q))}
    (parsed : decodeWordBytes q bytes = some w) :
    decodeWordBytes (q+s) bytes = some (padWord s w) := by
  unfold decodeWordBytes at parsed ⊢
  cases h : OwfCommit.V19GateStream.Read.result (OwfCommit.V19GateStream.readWord bytes.length bytes) with
  | none => simp [h] at parsed
  | some z =>
    obtain ⟨raw,tail⟩ := z
    cases tail with
    | nil =>
      simp only [h] at parsed ⊢
      exact decodeWord_pad s parsed
    | cons b tail => simp [h] at parsed

private theorem bind_parts {A B : Type} (p : Parser A) (f : A → Parser B)
    {input tail : List Bool} {b : B} (h : readResult ((p >>= f) input) = some (b,tail)) :
    ∃ a left, readResult (p input) = some (a,left) ∧ readResult (f a left) = some (b,tail) := by
  rw [OwfCommit.V19GateStream.Parser.result_bind] at h
  obtain ⟨⟨a,left⟩,first,second⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a,left,first,second⟩

private theorem unary_consumed {input tail : List Bool} {n : ℕ}
    (h : readResult (readNat input) = some (n,tail)) : input = unary n ++ tail := by
  induction input generalizing n tail with
  | nil => simp [OwfCommit.V19GateStream.Parser.unary] at h
  | cons b rest ih =>
    cases b with
    | false =>
      simp [OwfCommit.V19GateStream.Parser.unary] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | true =>
      cases e : readResult (readNat rest) with
      | none => simp [OwfCommit.V19GateStream.Parser.unary,e] at h
      | some z =>
        obtain ⟨m,left⟩ := z
        simp [OwfCommit.V19GateStream.Parser.unary,e] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [unary,List.replicate_succ,ih e]

private theorem bit_consumed {input tail : List Bool} {b : Bool}
    (h : readResult (readBit input) = some (b,tail)) : input = b :: tail := by
  cases input with
  | nil => simp [OwfCommit.V19GateStream.Parser.bit] at h
  | cons a rest =>
    simp [OwfCommit.V19GateStream.Parser.bit_result] at h
    exact congrArg₂ List.cons h.1 h.2

private theorem opcode_consumed {input tail : List Bool} {op : OwfCommit.V19GateStream.Opcode}
    (h : readResult (readOpcode input) = some (op,tail)) : input = opBits op ++ tail := by
  rcases input with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp [OwfCommit.V19GateStream.readOpcode,OwfCommit.V19GateStream.Parser.result_bind,
      OwfCommit.V19GateStream.Parser.bit] at h
  · simp [OwfCommit.V19GateStream.readOpcode,OwfCommit.V19GateStream.Parser.result_bind,
      OwfCommit.V19GateStream.Parser.bit] at h
  · simp [OwfCommit.V19GateStream.readOpcode,OwfCommit.V19GateStream.Parser.result_bind,
      OwfCommit.V19GateStream.Parser.bit] at h
  · cases a <;> cases b <;> cases c <;>
      simp only [OwfCommit.V19GateStream.readOpcode,OwfCommit.V19GateStream.Parser.result_bind,
        OwfCommit.V19GateStream.Parser.bit_result,Option.bind_some,OwfCommit.V19GateStream.opcode,
        OwfCommit.V19GateStream.Parser.result_pure,OwfCommit.V19GateStream.Parser.result_reject,
        Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    all_goals obtain ⟨rfl,rfl⟩ := h; rfl

private theorem unary_parts {A : Type} (f : ℕ → Parser A)
    {input tail : List Bool} {a : A} (h : readResult ((readNat >>= f) input) = some (a,tail)) :
    ∃ n left, input = unary n ++ left ∧ readResult (f n left) = some (a,tail) := by
  obtain ⟨n,left,read,rest⟩ := bind_parts readNat f h
  exact ⟨n,left,unary_consumed read,rest⟩

private theorem operands_consumed {op : OwfCommit.V19GateStream.Opcode} {input tail : List Bool}
    {g : Raw} (inv : Bool) (h : readResult (operandParser op input) = some (g,tail)) :
    encodeStep ⟨g,inv⟩ ++ tail = opBits op ++ inv :: input := by
  cases op with
  | h =>
    obtain ⟨a,left,rfl,rest⟩ := unary_parts (fun a => pure (Raw.h a)) h
    simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    simp [encodeStep,List.append_assoc]
  | t =>
    obtain ⟨a,left,rfl,rest⟩ := unary_parts (fun a => pure (Raw.t a)) h
    simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    simp [encodeStep,List.append_assoc]
  | x =>
    obtain ⟨a,left,rfl,rest⟩ := unary_parts (fun a => pure (Raw.x a)) h
    simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    simp [encodeStep,List.append_assoc]
  | cnot =>
    obtain ⟨a,left,rfl,rest⟩ := unary_parts (fun a => do pure (Raw.cnot a (← readNat))) h
    obtain ⟨b,last,rfl,done⟩ := unary_parts (fun b => pure (Raw.cnot a b)) rest
    simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    simp [encodeStep,List.append_assoc]
  | toffoli =>
    obtain ⟨a,left,rfl,rest₁⟩ := unary_parts
      (fun a => do pure (Raw.toffoli a (← readNat) (← readNat))) h
    obtain ⟨b,middle,rfl,rest₂⟩ := unary_parts (fun b => do pure (Raw.toffoli a b (← readNat))) rest₁
    obtain ⟨c,last,rfl,done⟩ := unary_parts (fun c => pure (Raw.toffoli a b c)) rest₂
    simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    simp [encodeStep,List.append_assoc]

private theorem step_consumed {input tail : List Bool} {s : RawStep}
    (h : readResult (readStep input) = some (s,tail)) : input = encodeStep s ++ tail := by
  obtain ⟨op,afterOp,hop,rest⟩ := bind_parts readOpcode
    (fun op => do
      let inv ← readBit
      let gate ← operandParser op
      pure (⟨gate,inv⟩ : RawStep)) h
  obtain ⟨inv,afterFlag,flag,rest⟩ := bind_parts readBit
    (fun inv => do pure (⟨(← operandParser op),inv⟩ : RawStep)) rest
  obtain ⟨gate,last,operands,done⟩ := bind_parts (operandParser op)
    (fun gate => pure (⟨gate,inv⟩ : RawStep)) rest
  simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at done
  obtain ⟨rfl,rfl⟩ := done
  rw [opcode_consumed hop,bit_consumed flag,operands_consumed inv operands]

private theorem word_consumed {fuel : ℕ} {input tail : List Bool} {w : List RawStep}
    (h : readResult (readWord fuel input) = some (w,tail)) : input = encodeWord w ++ tail := by
  induction fuel generalizing input tail w with
  | zero => simp [OwfCommit.V19GateStream.readWord,OwfCommit.V19GateStream.Parser.result_reject] at h
  | succ fuel ih =>
    cases input with
    | nil => simp [OwfCommit.V19GateStream.readWord,OwfCommit.V19GateStream.Parser.result_bind,
        OwfCommit.V19GateStream.Parser.bit] at h
    | cons b rest =>
      cases b with
      | false =>
        simp [OwfCommit.V19GateStream.readWord,OwfCommit.V19GateStream.Parser.result_bind,
          OwfCommit.V19GateStream.Parser.bit_result,OwfCommit.V19GateStream.Parser.result_pure] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
      | true =>
        cases hs : readResult (readStep rest) with
        | none =>
          simp [OwfCommit.V19GateStream.readWord,OwfCommit.V19GateStream.Parser.result_bind,
            OwfCommit.V19GateStream.Parser.bit_result,hs] at h
        | some one =>
          obtain ⟨s,left⟩ := one
          cases hr : readResult (readWord fuel left) with
          | none =>
            simp [OwfCommit.V19GateStream.readWord,OwfCommit.V19GateStream.Parser.result_bind,
              OwfCommit.V19GateStream.Parser.bit_result,hs,hr] at h
          | some two =>
            obtain ⟨word,last⟩ := two
            simp [OwfCommit.V19GateStream.readWord,OwfCommit.V19GateStream.Parser.result_bind,
              OwfCommit.V19GateStream.Parser.bit_result,OwfCommit.V19GateStream.Parser.result_pure,hs,hr] at h
            obtain ⟨rfl,rfl⟩ := h
            rw [step_consumed hs,ih hr]
            simp [encodeWord,List.append_assoc]

private theorem block_consumed {fuel : ℕ} {input tail : List Bool} {b : RawBlock}
    (h : readResult (readBlock fuel input) = some (b,tail)) : input = encodeRaw b ++ tail := by
  obtain ⟨q,one,e₀,h₁⟩ := unary_parts (fun q => do
    pure (⟨q,(← readWord fuel),(← readWord fuel),(← readWord fuel)⟩ : RawBlock)) h
  obtain ⟨a,two,e₁,h₂⟩ := bind_parts (readWord fuel)
    (fun a => do pure (⟨q,a,(← readWord fuel),(← readWord fuel)⟩ : RawBlock)) h₁
  obtain ⟨c,three,e₂,h₃⟩ := bind_parts (readWord fuel)
    (fun c => do pure (⟨q,a,c,(← readWord fuel)⟩ : RawBlock)) h₂
  obtain ⟨d,last,e₃,finish⟩ := bind_parts (readWord fuel) (fun d => pure (⟨q,a,c,d⟩ : RawBlock)) h₃
  simp only [OwfCommit.V19GateStream.Parser.result_pure,Option.some.injEq,Prod.mk.injEq] at finish
  obtain ⟨rfl,rfl⟩ := finish
  rw [e₀,word_consumed e₁,word_consumed e₂,word_consumed e₃]
  simp [encodeRaw,List.append_assoc]

/-- An accepted raw stream is already its canonical encoding. -/
theorem encodeRaw_of_decodeRaw {bytes : List Bool} {b : RawBlock} (parsed : decodeRaw bytes = some b) :
    encodeRaw b = bytes := by
  unfold decodeRaw at parsed
  cases h : readResult (readBlock bytes.length bytes) with
  | none => simp [h] at parsed
  | some x =>
    obtain ⟨c,tail⟩ := x
    cases tail with
    | nil =>
      simp [h] at parsed
      subst b
      simpa using (block_consumed h).symm
    | cons bit rest => simp [h] at parsed

/-- Every accepted word payload is its canonical terminated encoding. -/
theorem encodeWord_of_decodeWordBytes {q : ℕ} {bytes : List Bool} {w : List (Step gates (2^q))}
    (parsed : decodeWordBytes q bytes = some w) : encodeWord (w.map rawStep) = bytes := by
  unfold decodeWordBytes at parsed
  cases h : readResult (readWord bytes.length bytes) with
  | none => simp [h] at parsed
  | some x =>
    obtain ⟨raw,tail⟩ := x
    cases tail with
    | nil =>
      simp only [h] at parsed
      rw [rawWord_of_decodeWord parsed]
      simpa using (word_consumed h).symm
    | cons bit rest => simp [h] at parsed

end OwfCommit.V19GateStreamPaddingBytecode
