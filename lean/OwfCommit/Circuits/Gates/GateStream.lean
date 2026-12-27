import OwfCommit.Circuits.Gates.FiniteGateSet

/-!
# Binary descriptions of finite-gate circuits

A block records a unary qubit count and three terminated gate lists. Each instruction
specifies a gate, an adjoint flag and up to three unary addresses. The decoder checks
every address and consumes the whole input.
-/
namespace OwfCommit.GateStream

open FiniteGateSet SimulatorCost

/-- A parsed register width and instruction lists before validating the addresses. -/
structure RawBlock where
  qubits : ℕ
  forward : List RawStep
  matchPhase : List RawStep
  zeroPhase : List RawStep
  deriving Repr, DecidableEq

/-- The forward circuit and the two phase operations all act on the same checked register. -/
structure Block where
  qubits : ℕ
  forward : List (Step gates (2^qubits))
  matchPhase : List (Step gates (2^qubits))
  zeroPhase : List (Step gates (2^qubits))

def RawBlock.size (b : RawBlock) : ℕ :=
  b.qubits + b.forward.length + b.matchPhase.length + b.zeroPhase.length

/-- Number of qubits plus the total number of stored gates, counting each list once. -/
def Block.size (b : Block) : ℕ :=
  b.qubits + b.forward.length + b.matchPhase.length + b.zeroPhase.length

private structure Read (α : Type) where
  result : Option (α × List Bool)
  inspected : ℕ

private abbrev Parser (α : Type) := List Bool → Read α

namespace Parser

private def ret (a : α) : Parser α := fun bits => ⟨some (a, bits), 0⟩
private def reject : Parser α := fun _ => ⟨none, 0⟩

private def thenRead (p : Parser α) (k : α → Parser β) : Parser β := fun input =>
  let first := p input
  match first.result with
  | none => ⟨none, first.inspected⟩
  | some (a, rest) =>
    let second := k a rest
    ⟨second.result, first.inspected + second.inspected⟩

private instance : Monad Parser where
  pure := ret
  bind := thenRead

@[simp] private theorem result_pure (a : α) (input : List Bool) :
    ((pure a : Parser α) input).result = some (a, input) := rfl

@[simp] private theorem result_reject (input : List Bool) : (reject (α := α) input).result = none := rfl

@[simp] private theorem result_bind (p : Parser α) (k : α → Parser β) (input : List Bool) :
    ((p >>= k) input).result = ((p input).result).bind (fun (a, rest) => (k a rest).result) := by
  change (thenRead p k input).result = _
  cases h : (p input).result with
  | none => simp [thenRead,h]
  | some a => cases a; simp [thenRead,h]

private def Bounded (p : Parser α) : Prop :=
  ∀ input, (p input).inspected + ((p input).result.elim 0 (fun a => a.2.length)) ≤ input.length

private theorem bounded_pure (a : α) : Bounded (pure a : Parser α) := by
  intro input
  change 0 + input.length ≤ input.length
  simp

private theorem bounded_reject : Bounded (reject (α := α)) := by
  intro input
  change 0 ≤ input.length
  omega

private theorem bounded_bind {p : Parser α} {k : α → Parser β}
    (hp : Bounded p) (hk : ∀ a, Bounded (k a)) : Bounded (p >>= k) := by
  intro input
  have first := hp input
  change (thenRead p k input).inspected + _ ≤ _
  cases h : (p input).result with
  | none => simpa [thenRead, h] using first
  | some pair =>
    obtain ⟨a, rest⟩ := pair
    have second := hk a rest
    simp only [h, Option.elim] at first
    change (thenRead p k input).inspected + (thenRead p k input).result.elim 0 _ ≤ _
    simp only [thenRead, h]
    omega

private def bit : Parser Bool
  | [] => ⟨none, 0⟩
  | b::rest => ⟨some (b, rest), 1⟩

@[simp] private theorem bit_result (b : Bool) (rest : List Bool) :
    (bit (b::rest)).result = some (b, rest) := rfl

private theorem bounded_bit : Bounded bit := by
  intro input
  cases input with
  | nil => decide
  | cons b rest => change 1+rest.length ≤ rest.length+1; omega

private def unary : Parser ℕ
  | [] => ⟨none, 0⟩
  | false::rest => ⟨some (0, rest), 1⟩
  | true::rest =>
    let read := unary rest
    ⟨read.result.map (fun (a, left) => (a+1, left)), read.inspected+1⟩

private theorem bounded_unary : Bounded unary := by
  intro input
  induction input with
  | nil => decide
  | cons b rest ih =>
    cases b with
    | false => change 1+rest.length ≤ rest.length+1; omega
    | true =>
      cases h : (unary rest).result with
      | none => simp [unary, h] at ih ⊢; omega
      | some pair => obtain ⟨n, left⟩ := pair; simp [unary, h] at ih ⊢; omega

end Parser

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

@[simp] private theorem unary_roundtrip (n : ℕ) (tail : List Bool) :
    (Parser.unary (unary n ++ tail)).result = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have start : unary (n+1) = true :: unary n := by simp [unary,List.replicate_succ]
    rw [start, List.cons_append, Parser.unary]
    change ((Parser.unary (unary n ++ tail)).result.map (fun (a,left) => (a+1,left))) = _
    rw [ih]
    rfl

private theorem unary_size {input : List Bool} {n : ℕ} {tail : List Bool}
    (h : (Parser.unary input).result = some (n, tail)) : n+1+tail.length = input.length := by
  induction input generalizing n tail with
  | nil => simp [Parser.unary] at h
  | cons b rest ih =>
    cases b with
    | false => simp [Parser.unary] at h; rcases h with ⟨rfl,rfl⟩; simp; omega
    | true =>
      cases e : (Parser.unary rest).result with
      | none => simp [Parser.unary, e] at h
      | some pair =>
        obtain ⟨m, left⟩ := pair
        simp [Parser.unary,e] at h
        obtain ⟨rfl,rfl⟩ := h
        have := ih e
        simp only [List.length_cons]
        omega

private inductive Opcode where
  | h | t | x | cnot | toffoli

private def Opcode.bits : Opcode → List Bool
  | .h => [false,false,false]
  | .t => [false,false,true]
  | .x => [false,true,false]
  | .cnot => [false,true,true]
  | .toffoli => [true,false,false]

private def opcode : Bool → Bool → Bool → Parser Opcode
  | false,false,false => pure .h
  | false,false,true => pure .t
  | false,true,false => pure .x
  | false,true,true => pure .cnot
  | true,false,false => pure .toffoli
  | _,_,_ => Parser.reject

private def readOpcode : Parser Opcode := do
  let a ← Parser.bit
  let b ← Parser.bit
  let c ← Parser.bit
  opcode a b c

private theorem readOpcode_bounded : Parser.Bounded readOpcode := by
  refine Parser.bounded_bind Parser.bounded_bit fun a =>
    Parser.bounded_bind Parser.bounded_bit fun b => Parser.bounded_bind Parser.bounded_bit fun c => ?_
  cases a <;> cases b <;> cases c <;> first | exact Parser.bounded_pure _ | exact Parser.bounded_reject

private def operands (op : Opcode) : Parser Raw :=
  match op with
  | .h => do pure (.h (← Parser.unary))
  | .t => do pure (.t (← Parser.unary))
  | .x => do pure (.x (← Parser.unary))
  | .cnot => do pure (.cnot (← Parser.unary) (← Parser.unary))
  | .toffoli => do pure (.toffoli (← Parser.unary) (← Parser.unary) (← Parser.unary))

private theorem operands_bounded (op : Opcode) : Parser.Bounded (operands op) := by
  cases op <;> simp only [operands] <;>
    repeat' (first | (apply Parser.bounded_bind Parser.bounded_unary; intro) | apply Parser.bounded_pure)

private def readStep : Parser RawStep := do
  let op ← readOpcode
  let inverse ← Parser.bit
  let gate ← operands op
  pure ⟨gate,inverse⟩

private theorem readStep_bounded : Parser.Bounded readStep :=
  Parser.bounded_bind readOpcode_bounded fun op =>
    Parser.bounded_bind Parser.bounded_bit fun inv =>
      Parser.bounded_bind (operands_bounded op) fun gate => Parser.bounded_pure (⟨gate,inv⟩ : RawStep)

def encodeStep (s : RawStep) : List Bool :=
  let fields (op : Opcode) (addresses : List ℕ) := op.bits ++ s.inverse :: addresses.flatMap unary
  match s.gate with
  | .h i => fields .h [i]
  | .t i => fields .t [i]
  | .x i => fields .x [i]
  | .cnot i j => fields .cnot [i,j]
  | .toffoli i j k => fields .toffoli [i,j,k]

@[simp] private theorem readStep_encode (s : RawStep) (tail : List Bool) :
    (readStep (encodeStep s ++ tail)).result = some (s, tail) := by
  obtain ⟨g,inv⟩ := s
  cases g <;> simp [readStep, readOpcode, opcode, encodeStep, Opcode.bits, operands, List.append_assoc]

def encodeWord : List RawStep → List Bool
  | [] => [false]
  | s :: rest => true :: (encodeStep s ++ encodeWord rest)

private def readWord : ℕ → Parser (List RawStep)
  | 0 => Parser.reject
  | fuel+1 => do
    if ← Parser.bit then
      let s ← readStep
      return s :: (← readWord fuel)
    else pure []

private theorem readWord_bounded (fuel : ℕ) : Parser.Bounded (readWord fuel) := by
  induction fuel with
  | zero => exact Parser.bounded_reject
  | succ fuel ih =>
    refine Parser.bounded_bind Parser.bounded_bit fun b => ?_
    cases b
    · exact Parser.bounded_pure []
    · exact Parser.bounded_bind readStep_bounded fun s =>
        Parser.bounded_bind ih fun rest => Parser.bounded_pure (s::rest)

@[simp] private theorem readWord_encode (word : List RawStep) (tail : List Bool) (fuel : ℕ)
    (enough : word.length < fuel) : (readWord fuel (encodeWord word ++ tail)).result = some (word,tail) := by
  induction word generalizing fuel with
  | nil => cases fuel <;> simp [encodeWord, readWord] at enough ⊢
  | cons s rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have sufficient : rest.length < fuel := by simpa using enough
      simp [encodeWord, readWord, List.append_assoc, ih fuel sufficient]

private theorem readWord_size {fuel : ℕ} {input tail : List Bool} {word : List RawStep}
    (h : (readWord fuel input).result = some (word,tail)) : word.length+1+tail.length ≤ input.length := by
  induction fuel generalizing input tail word with
  | zero => simp [readWord] at h
  | succ fuel ih =>
    cases input with
    | nil => simp [readWord, Parser.bit] at h
    | cons b rest =>
      cases b with
      | false => simp [readWord] at h; obtain ⟨rfl,rfl⟩ := h; simp; omega
      | true =>
        cases hs : (readStep rest).result with
        | none => simp [readWord, hs] at h
        | some pair =>
          obtain ⟨s,left⟩ := pair
          have first := readStep_bounded rest
          simp only [hs, Option.elim] at first
          cases hr : (readWord fuel left).result with
          | none => simp [readWord, hs, hr] at h
          | some answer =>
            obtain ⟨w,last⟩ := answer
            simp [readWord,hs,hr] at h
            obtain ⟨rfl,rfl⟩ := h
            have bound := ih hr
            simp only [List.length_cons]
            omega

private theorem encodeWord_size (word : List RawStep) : word.length < (encodeWord word).length := by
  induction word with
  | nil => decide
  | cons s rest ih => simp [encodeWord]; omega

def encodeRaw (b : RawBlock) : List Bool :=
  unary b.qubits ++ encodeWord b.forward ++ encodeWord b.matchPhase ++ encodeWord b.zeroPhase

private def readBlock (fuel : ℕ) : Parser RawBlock := do
  let q ← Parser.unary
  let forward ← readWord fuel
  let matchPhase ← readWord fuel
  let zeroPhase ← readWord fuel
  pure ⟨q,forward,matchPhase,zeroPhase⟩

private theorem readBlock_bounded (fuel : ℕ) : Parser.Bounded (readBlock fuel) :=
  Parser.bounded_bind Parser.bounded_unary fun q =>
    Parser.bounded_bind (readWord_bounded fuel) fun a =>
    Parser.bounded_bind (readWord_bounded fuel) fun b =>
    Parser.bounded_bind (readWord_bounded fuel) fun c => Parser.bounded_pure (⟨q,a,b,c⟩ : RawBlock)

private theorem readBlock_size {fuel : ℕ} {input tail : List Bool} {b : RawBlock}
    (h : (readBlock fuel input).result = some (b,tail)) : b.size + tail.length ≤ input.length := by
  simp only [readBlock, Parser.result_bind] at h
  cases hq : (Parser.unary input).result with
  | none => simp [hq] at h
  | some pair =>
    obtain ⟨q,input₁⟩ := pair
    cases h₁ : (readWord fuel input₁).result with
    | none => simp [hq,h₁] at h
    | some one =>
      obtain ⟨a,input₂⟩ := one
      cases h₂ : (readWord fuel input₂).result with
      | none => simp [hq,h₁,h₂] at h
      | some two =>
        obtain ⟨b',input₃⟩ := two
        cases h₃ : (readWord fuel input₃).result with
        | none => simp [hq,h₁,h₂,h₃] at h
        | some three =>
          obtain ⟨c,last⟩ := three
          simp [hq,h₁,h₂,h₃] at h
          obtain ⟨rfl,rfl⟩ := h
          have bn := unary_size hq
          have b₁ := readWord_size h₁
          have b₂ := readWord_size h₂
          have b₃ := readWord_size h₃
          simp only [RawBlock.size]
          omega

def decodeRaw (input : List Bool) : Option RawBlock := do
  let (block, rest) ← (readBlock input.length input).result
  match rest with
  | [] => some block
  | _::_ => none

private theorem readBlock_encode (b : RawBlock) (trailing : List Bool) :
    (readBlock (encodeRaw b ++ trailing).length (encodeRaw b ++ trailing)).result = some (b,trailing) := by
  have first := encodeWord_size b.forward
  have second := encodeWord_size b.matchPhase
  have third := encodeWord_size b.zeroPhase
  let fuel := (encodeRaw b ++ trailing).length
  have bound (w : List RawStep) (hw : w = b.forward ∨ w = b.matchPhase ∨ w = b.zeroPhase) :
      w.length < fuel := by
    simp only [fuel, encodeRaw, List.length_append]
    rcases hw with rfl | rfl | rfl <;> omega
  change (readBlock fuel (encodeRaw b ++ trailing)).result = _
  simp only [encodeRaw, List.append_assoc, readBlock, Parser.result_bind, unary_roundtrip,
    Option.bind_some]
  rw [readWord_encode b.forward _ _ (bound _ (Or.inl rfl))]
  simp only [Option.bind_some]
  rw [readWord_encode b.matchPhase _ _ (bound _ (Or.inr (Or.inl rfl)))]
  simp only [Option.bind_some]
  rw [readWord_encode b.zeroPhase _ _ (bound _ (Or.inr (Or.inr rfl)))]
  cases b
  rfl

@[simp] theorem decodeRaw_encodeRaw (b : RawBlock) : decodeRaw (encodeRaw b) = some b := by
  have h := readBlock_encode b []
  simp only [List.append_nil] at h
  simp [decodeRaw, h]

theorem decodeRaw_trailing (b : RawBlock) (bit : Bool) (tail : List Bool) :
    decodeRaw (encodeRaw b ++ bit::tail) = none := by
  unfold decodeRaw
  rw [readBlock_encode]
  rfl

theorem decodeRaw_size {input : List Bool} {b : RawBlock} (h : decodeRaw input = some b) :
    b.size ≤ input.length := by
  cases e : (readBlock input.length input).result with
  | none => simp [decodeRaw,e] at h
  | some pair =>
    obtain ⟨block,rest⟩ := pair
    cases rest with
    | nil => simp [decodeRaw,e] at h; subst block; simpa using readBlock_size e
    | cons bit rest => simp [decodeRaw,e] at h

/-- Check all three instruction lists against the declared register width and the
distinctness conditions on controls and targets. -/
def validate (b : RawBlock) : Option Block := do
  let forward ← b.forward.mapM (decodeStep b.qubits)
  let matchPhase ← b.matchPhase.mapM (decodeStep b.qubits)
  let zeroPhase ← b.zeroPhase.mapM (decodeStep b.qubits)
  pure ⟨b.qubits,forward,matchPhase,zeroPhase⟩

/-- Parse the full stream and validate every gate. -/
def decode (input : List Bool) : Option Block := (decodeRaw input).bind validate

def rawStep {q : ℕ} (s : Step gates (2^q)) : RawStep := ⟨s.1.command.raw,s.2⟩

@[simp] theorem decodeStep_rawStep {q : ℕ} (s : Step gates (2^q)) :
    decodeStep q (rawStep s) = some s := by
  obtain ⟨⟨width,dim,g⟩,inverse⟩ := s
  obtain rfl : width = q := Nat.pow_right_injective (by decide : 1 < 2) dim
  exact decodeStep_raw g inverse

def Block.raw (b : Block) : RawBlock :=
  ⟨b.qubits,b.forward.map rawStep,b.matchPhase.map rawStep,b.zeroPhase.map rawStep⟩

def encode (b : Block) : List Bool := encodeRaw b.raw

@[simp] private theorem validate_word_raw {q : ℕ} (w : List (Step gates (2^q))) :
    (w.map rawStep).mapM (decodeStep q) = some w := by
  induction w with
  | nil => rfl
  | cons s rest ih => simp only [List.map_cons,List.mapM_cons,decodeStep_rawStep,ih]; rfl

@[simp] theorem decode_encode (b : Block) : decode (encode b) = some b := by
  cases b
  simp only [decode,encode,decodeRaw_encodeRaw,Option.bind_some,Block.raw,validate,validate_word_raw]
  rfl

/-- Appending any nonempty suffix to the encoding of a block makes decoding fail. -/
theorem decode_trailing (b : Block) (bit : Bool) (tail : List Bool) :
    decode (encode b ++ bit::tail) = none := by
  simp [decode,encode,decodeRaw_trailing]

private theorem mapM_length {f : α → Option β} {a : List α} {b : List β}
    (h : a.mapM f = some b) : b.length = a.length := by
  induction a generalizing b with
  | nil => simp at h; subst b; rfl
  | cons x rest ih =>
    cases e : f x with
    | none => simp [List.mapM_cons,e] at h
    | some y =>
      cases r : rest.mapM f with
      | none => simp [List.mapM_cons,e,r] at h
      | some tail => simp [List.mapM_cons,e,r] at h; subst b; simp [ih r]

private theorem validate_size {a : RawBlock} {b : Block} (h : validate a = some b) : b.size = a.size := by
  cases e : a.forward.mapM (decodeStep a.qubits) with
  | none => simp [validate,e] at h
  | some x =>
    cases f : a.matchPhase.mapM (decodeStep a.qubits) with
    | none => simp [validate,e,f] at h
    | some y =>
      cases g : a.zeroPhase.mapM (decodeStep a.qubits) with
      | none => simp [validate,e,f,g] at h
      | some z => simp [validate,e,f,g] at h; subst b; simp [Block.size,RawBlock.size,mapM_length e,mapM_length f,mapM_length g]

/-- A valid stream contains at least as many bits as the sum of its register width and gate
count. -/
theorem decode_size {input : List Bool} {b : Block} (h : decode input = some b) :
    b.size ≤ input.length := by
  obtain ⟨raw,parsed,checked⟩ := Option.bind_eq_some_iff.mp h
  rw [validate_size checked]
  exact decodeRaw_size parsed

/-- A check charges six possible comparisons (three bounds and three
distinctness tests) on counters bounded by the full unary input length,
plus the work of building the finite instruction. -/
private def checkWord (q width : ℕ) : List RawStep → Option (List (Step gates (2^q))) × ℕ
  | [] => (some [],1)
  | s::rest =>
    match decodeStep q s with
    | none => (none,16*(width+1))
    | some next =>
      let tail := checkWord q width rest
      (tail.1.map (next::·),16*(width+1)+tail.2)

private theorem checkWord_result (q width : ℕ) (word : List RawStep) :
    (checkWord q width word).1 = word.mapM (decodeStep q) := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
    cases h : decodeStep q s with
    | none => simp [checkWord,List.mapM_cons,h]
    | some g =>
      simp only [checkWord,h,ih,List.mapM_cons]
      cases (rest.mapM (decodeStep q)) <;> rfl

private theorem checkWord_bound (q width : ℕ) (word : List RawStep) :
    (checkWord q width word).2 ≤ 16*(width+1)*word.length+1 := by
  induction word with
  | nil => simp [checkWord]
  | cons s rest ih =>
    have distribute := Nat.mul_succ (16*(width+1)) rest.length
    cases h : decodeStep q s <;> simp only [checkWord,h,List.length_cons,distribute]
    · omega
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.add_le_add_left ih (16*(width+1))

/-- Meter the initial length scan, the inspected framing bits, the final
end check, and the checks performed on the three lists of raw gates. -/
def decodeMetered (bits : List Bool) : Option Block × ℕ :=
  let width := bits.length
  let scanned := readBlock width bits
  let framingCost := width + scanned.inspected + 1
  match scanned.result with
  | some (raw,[]) =>
    let a := checkWord raw.qubits width raw.forward
    let b := checkWord raw.qubits width raw.matchPhase
    let c := checkWord raw.qubits width raw.zeroPhase
    let result := do
      let a' ← a.1
      let b' ← b.1
      let c' ← c.1
      pure (⟨raw.qubits,a',b',c'⟩ : Block)
    (result,framingCost+a.2+b.2+c.2)
  | _ => (none,framingCost)

@[simp] theorem decodeMetered_fst (bits : List Bool) : (decodeMetered bits).1 = decode bits := by
  cases h : (readBlock bits.length bits).result with
  | none => simp [decodeMetered,decode,decodeRaw,h]
  | some pair =>
    obtain ⟨raw,rest⟩ := pair
    cases rest <;> simp [decodeMetered,decode,decodeRaw,h,validate,checkWord_result]

/-- The total decoding cost is at most quadratic in the stream length plus one, on both
success and failure. -/
theorem decodeMetered_bound (bits : List Bool) : (decodeMetered bits).2 ≤ 20*(bits.length+1)^2 := by
  let n := bits.length
  have parsed := readBlock_bounded n bits
  have scan : (readBlock n bits).inspected ≤ n := by
    change (readBlock n bits).inspected + _ ≤ n at parsed
    omega
  have envelope : n+n+1 + (16*(n+1)*n+3) ≤ 20*(n+1)^2 := by nlinarith
  cases h : (readBlock n bits).result with
  | none =>
    change (decodeMetered bits).2 ≤ 20*(n+1)^2
    simp only [decodeMetered, ← show n = bits.length from rfl, h]
    omega
  | some pair =>
    obtain ⟨raw,rest⟩ := pair
    cases rest with
    | cons bit rest =>
      simp only [decodeMetered, ← show n = bits.length from rfl, h]
      omega
    | nil =>
      have size := readBlock_size h
      have len : raw.forward.length + raw.matchPhase.length + raw.zeroPhase.length ≤ n := by
        simp only [RawBlock.size, List.length_nil, Nat.add_zero] at size
        omega
      have a := checkWord_bound raw.qubits n raw.forward
      have b := checkWord_bound raw.qubits n raw.matchPhase
      have c := checkWord_bound raw.qubits n raw.zeroPhase
      let fee := 16*(n+1)
      change (checkWord raw.qubits n raw.forward).2 ≤ fee*raw.forward.length+1 at a
      change (checkWord raw.qubits n raw.matchPhase).2 ≤ fee*raw.matchPhase.length+1 at b
      change (checkWord raw.qubits n raw.zeroPhase).2 ≤ fee*raw.zeroPhase.length+1 at c
      change n+n+1+(fee*n+3) ≤ 20*(n+1)^2 at envelope
      have total := Nat.mul_le_mul_left fee len
      have distribute : fee*(raw.forward.length + raw.matchPhase.length + raw.zeroPhase.length) =
          fee*raw.forward.length + fee*raw.matchPhase.length + fee*raw.zeroPhase.length := by ring
      rw [distribute] at total
      simp only [decodeMetered, ← show n = bits.length from rfl, h]
      omega

/-- Continuing the input after a completed parse leaves the new suffix
unconsumed. The right parser may have a larger instruction-count limit. -/
private def Continues (p q : Parser α) : Prop :=
  ∀ {input a rest}, (p input).result = some (a,rest) → ∀ suffix,
    (q (input ++ suffix)).result = some (a,rest ++ suffix)

private theorem continues_pure (a : α) : Continues (pure a : Parser α) (pure a) := by
  intro input x rest h suffix
  simp only [Parser.result_pure, Option.some.injEq,Prod.mk.injEq] at h ⊢
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

private theorem continues_reject (p : Parser α) : Continues Parser.reject p := by
  intro input a rest h
  simp at h

private theorem continues_bind {p q : Parser α} {k l : α → Parser β}
    (hp : Continues p q) (hk : ∀ a, Continues (k a) (l a)) : Continues (p >>= k) (q >>= l) := by
  intro input b rest h suffix
  rw [Parser.result_bind] at h ⊢
  obtain ⟨⟨a,left⟩,first,second⟩ := Option.bind_eq_some_iff.mp h
  rw [hp first suffix]
  exact hk a second suffix

private theorem continues_bit : Continues Parser.bit Parser.bit := by
  intro input a rest h suffix
  cases input with
  | nil => simp [Parser.bit] at h
  | cons bit tail =>
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

private theorem continues_unary : Continues Parser.unary Parser.unary := by
  intro input a rest h suffix
  induction input generalizing a rest with
  | nil => simp [Parser.unary] at h
  | cons bit tail ih =>
    cases bit with
    | false =>
      simp [Parser.unary] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | true =>
      cases e : (Parser.unary tail).result with
      | none => simp [Parser.unary,e] at h
      | some pair =>
        obtain ⟨b,left⟩ := pair
        simp [Parser.unary,e] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [Parser.unary, ih e]

private theorem continues_opcode : Continues readOpcode readOpcode := by
  refine continues_bind continues_bit fun a =>
    continues_bind continues_bit fun b => continues_bind continues_bit fun c => ?_
  cases a <;> cases b <;> cases c <;> first | exact continues_pure _ | exact continues_reject _

private theorem continues_operands (op : Opcode) : Continues (operands op) (operands op) := by
  cases op <;> simp only [operands] <;>
    repeat' (first | (apply continues_bind continues_unary; intro) | apply continues_pure)

private theorem continues_step : Continues readStep readStep :=
  continues_bind continues_opcode fun op => continues_bind continues_bit fun inv =>
    continues_bind (continues_operands op) fun gate => continues_pure (⟨gate,inv⟩ : RawStep)

private theorem continues_word {fuel larger : ℕ} (le : fuel ≤ larger) :
    Continues (readWord fuel) (readWord larger) := by
  induction fuel generalizing larger with
  | zero => exact continues_reject _
  | succ fuel ih =>
    cases larger with
    | zero => omega
    | succ larger =>
      refine continues_bind continues_bit fun b => ?_
      cases b
      · exact continues_pure []
      · exact continues_bind continues_step fun s =>
          continues_bind (ih (Nat.le_of_succ_le_succ le)) fun rest => continues_pure (s::rest)

private theorem continues_block {fuel larger : ℕ} (le : fuel ≤ larger) :
    Continues (readBlock fuel) (readBlock larger) :=
  continues_bind continues_unary fun q =>
    continues_bind (continues_word le) fun a => continues_bind (continues_word le) fun b =>
    continues_bind (continues_word le) fun c => continues_pure (⟨q,a,b,c⟩ : RawBlock)

theorem decodeRaw_truncated (block : RawBlock) (frontBits : List Bool) (next : Bool) (rest : List Bool)
    (h : frontBits ++ next::rest = encodeRaw block) : decodeRaw frontBits = none := by
  cases e : (readBlock frontBits.length frontBits).result with
  | none => simp [decodeRaw,e]
  | some pair =>
    obtain ⟨parsed,left⟩ := pair
    cases left with
    | cons bit tail => simp [decodeRaw,e]
    | nil =>
      have length : frontBits.length ≤ (frontBits ++ next::rest).length := by simp
      have continued := continues_block length e (next::rest)
      rw [h] at continued
      have complete := readBlock_encode block []
      simp only [List.append_nil] at complete
      rw [complete] at continued
      simp at continued

/-- A proper prefix of the encoding of a valid block cannot decode as a complete block. -/
theorem decode_truncated (block : Block) (frontBits : List Bool) (next : Bool) (rest : List Bool)
    (h : frontBits ++ next::rest = encode block) : decode frontBits = none := by
  rw [decode, decodeRaw_truncated block.raw frontBits next rest h]
  rfl

private theorem mapM_rejects {f : α → Option β} {x : α} (h : f x = none) (word : List α)
    (included : x ∈ word) : word.mapM f = none := by
  induction word with
  | nil => simp at included
  | cons y rest ih =>
    rcases List.mem_cons.mp included with same | later
    · subst y; simp [List.mapM_cons,h]
    · cases e : f y <;> simp [List.mapM_cons,e,ih later]

/-- The typed parser rejects an out-of-range or repeated wire address in
any of the three nominally framed gate lists. -/
theorem decode_invalid (b : RawBlock) (s : RawStep)
    (included : s ∈ b.forward ++ b.matchPhase ++ b.zeroPhase)
    (invalid : s.gate.valid b.qubits = false) : decode (encodeRaw b) = none := by
  have rejects : decodeStep b.qubits s = none := by
    cases h : FiniteGateSet.decode b.qubits s.gate with
    | none => simp [decodeStep,h]
    | some _ => simp [Raw.valid,h] at invalid
  rw [decode,decodeRaw_encodeRaw,Option.bind_some]
  simp only [List.mem_append] at included
  rcases included with (h | h) | h
  · simp [validate,mapM_rejects rejects b.forward h]
  · cases e : b.forward.mapM (decodeStep b.qubits) <;>
      simp [validate,e,mapM_rejects rejects b.matchPhase h]
  · cases e : b.forward.mapM (decodeStep b.qubits) <;>
      cases f : b.matchPhase.mapM (decodeStep b.qubits) <;>
      simp [validate,e,f,mapM_rejects rejects b.zeroPhase h]

end OwfCommit.GateStream
