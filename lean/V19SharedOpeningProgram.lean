import V19SharedOpeningCapacity
import V19RoundInput

/-! The graph prover's forward words and measured reports come from two
fixed finite programs. Public queries are recoverable from their wire format. -/
namespace OwfCommit.V19SharedOpeningProgram

open ArgumentReduction ClassicalInteraction NativeSenderOpening ProverInstruments RelationExecution
open HamiltonianProtocol GraphInteraction V19NPReachableRows V19SharedOpening
open V19UniformWordMachine SimulatorCost

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

inductive Query where
  | source (n : ℕ)
  | start (n : ℕ) (row : Row Message)
  | send (n : ℕ) (row : Row Message) (edge : Edge row.graph.vertices) (transcript : Transcript)
  | answer (n : ℕ) (row : Row Message) (challenge : Bool)

namespace Query

open V19NPRowCodec

private def edgeWord {h : ℕ} (e : Edge h) : Message := encodeNat e.val.1.val ++ encodeNat e.val.2.val

private def readEdge (h : ℕ) (input : Message) : Option (Edge h × Message) := do
  let (u,rest) ← parseNat input
  let (v,tail) ← parseNat rest
  if hu : u < h then
    if hv : v < h then
      if ordered : u < v then some (⟨(⟨u,hu⟩,⟨v,hv⟩),ordered⟩,tail) else none
    else none
  else none

private theorem readEdge_encode {h : ℕ} (e : Edge h) (tail : Message) :
    readEdge h (edgeWord e ++ tail) = some (e,tail) := by
  rcases e with ⟨⟨u,v⟩,ordered⟩
  simp [readEdge,edgeWord,List.append_assoc,parseNat_append,u.isLt,v.isLt]
  exact ordered

def encode : Query → Message
  | .source n => false::false::V19GateStream.unary n
  | .start n row => false::true::(V19GateStream.unary n ++ V19NPRowCodec.encode controlCodec row)
  | .send n row edge t => true::false::(V19GateStream.unary n ++ V19NPRowCodec.encode controlCodec row ++
      edgeWord edge ++ encodeTranscript t)
  | .answer n row b => true::true::(V19GateStream.unary n ++ V19NPRowCodec.encode controlCodec row ++ [b])

/-- Parse a full public query, retaining the measured environment bits which
the observer receives immediately after the query. -/
def parse : Message → Option (Query × Message)
  | false::false::bits => do
    let (n,rest) ← GraphWire.readUnary bits
    pure (.source n,rest)
  | false::true::bits => do
    let (n,rest) ← GraphWire.readUnary bits
    let (row,rest) ← V19NPRowCodec.parse controlCodec rest
    pure (.start n row,rest)
  | true::false::bits => do
    let (n,rest) ← GraphWire.readUnary bits
    let (row,rest) ← V19NPRowCodec.parse controlCodec rest
    let (edge,rest) ← readEdge row.graph.vertices rest
    let (t,rest) ← parseTranscript rest
    pure (.send n row edge t,rest)
  | true::true::bits => do
    let (n,rest) ← GraphWire.readUnary bits
    let (row,rest) ← V19NPRowCodec.parse controlCodec rest
    match rest with
    | b::tail => some (.answer n row b,tail)
    | [] => none
  | _ => none

@[simp] private theorem unary_parse (n : ℕ) (tail : Message) :
    GraphWire.readUnary (V19GateStream.unary n ++ tail) = some (n,tail) := by
  simp [V19GateStream.unary,List.append_assoc]

@[simp] theorem parse_encode (q : Query) (tail : Message) : parse (q.encode ++ tail) = some (q,tail) := by
  cases q <;> simp [encode,parse,List.append_assoc,parse_append,readEdge_encode,parseTranscript_append]

theorem encode_injective : Function.Injective encode := by
  intro a b same
  have parsed := congrArg (fun bits => parse (bits++[])) same
  have result : (a,([] : Message)) = (b,[]) := Option.some.inj (by simpa only [parse_encode] using parsed)
  exact congrArg Prod.fst result

end Query

/-- Two fixed finite classical machine tables. Each invocation gets only
its serialized query and, for the observer, the measured environment. -/
structure Hardware where
  gates : Machine
  observer : Machine

section Guard

private def shiftLabel (p : V19UniformWordMachine.Program) (i : Fin (p.extraLabels+1)) : Fin (p.extraLabels+3) :=
  ⟨i.val+2,by omega⟩

private def shiftInstruction (p : V19UniformWordMachine.Program) :
    Instruction (Fin (p.extraStacks+1)) (Fin (p.extraLabels+1)) →
      Instruction (Fin (p.extraStacks+1)) (Fin (p.extraLabels+3))
  | .halt => .halt
  | .jump next => .jump (shiftLabel p next)
  | .push s b next => .push s b (shiftLabel p next)
  | .pop s empty zero one => .pop s (shiftLabel p empty) (shiftLabel p zero) (shiftLabel p one)
  | .emit b next => .emit b (shiftLabel p next)

/-- A false leading bit aborts before entering the observer's own table.
The true branch enters the original entry label after consuming that bit. -/
def guardProgram (p : V19UniformWordMachine.Program) : V19UniformWordMachine.Program :=
  ⟨p.extraStacks,p.extraLabels+2,Vector.ofFn fun i =>
    if first : i.val = 0 then .pop 0 1 1 (shiftLabel p 0)
    else if stop : i.val = 1 then .halt
    else shiftInstruction p (p.table[i.val-2]'(by have := i.isLt; omega))⟩

def guarded (M : Machine) : Machine := ⟨guardProgram M.program,M.coefficient+1,M.degree⟩

private theorem guard_head (p : V19UniformWordMachine.Program) (tail : Message) :
    (guardProgram p).step ((guardProgram p).start (false::tail)) =
      .advance ⟨1,((guardProgram p).start (false::tail)).cells.set 0 tail (by simp [guardProgram])⟩ none := by
  simp [V19UniformWordMachine.Program.step,V19UniformWordMachine.Program.start,guardProgram]

private theorem guard_halt (p : V19UniformWordMachine.Program)
    (cells : Vector (List Bool) ((guardProgram p).extraStacks+1)) :
    (guardProgram p).step ⟨1,cells⟩ = .halt := by
  simp [V19UniformWordMachine.Program.step,guardProgram]

theorem guarded_false (M : Machine) (n : ℕ) (tail : Message) :
    (observe (guarded M) n (false::tail)).val = [] := by
  have value : ∀ fuel,
      (guardProgram M.program).run fuel (false::tail) = none ∨
      (guardProgram M.program).run fuel (false::tail) = some ⟨[],2⟩ := by
    intro fuel
    cases fuel with
    | zero => exact Or.inl rfl
    | succ fuel =>
      unfold V19UniformWordMachine.Program.run
      rw [V19UniformWordMachine.Program.eval,guard_head]
      cases fuel with
      | zero => exact Or.inl rfl
      | succ fuel =>
        right
        change (V19UniformWordMachine.Program.eval _ (fuel+1) _).map (Result.prepend none) = _
        rw [V19UniformWordMachine.Program.eval,guard_halt]
        rfl
  rcases value ((guarded M).fuel n) with noResult | stop
  · have h : (guarded M).run n (false::tail) = none := noResult
    unfold observe
    split <;> simp_all
  · have h : (guarded M).run n (false::tail) = some ⟨[],2⟩ := stop
    unfold observe
    split <;> simp_all

private def shiftConfig (p : V19UniformWordMachine.Program) (c : Config p) : Config (guardProgram p) :=
  ⟨shiftLabel p c.label,c.cells⟩

private def shiftTransition (p : V19UniformWordMachine.Program) : Transition p → Transition (guardProgram p)
  | .halt => .halt
  | .advance c output => .advance (shiftConfig p c) output

private theorem shift_slot (p : V19UniformWordMachine.Program) (i : Fin (p.extraLabels+1)) :
    (guardProgram p).table[(shiftLabel p i).val]'(shiftLabel p i).isLt =
      shiftInstruction p (p.table[i.val]'i.isLt) := by
  have noStop : i.val+2 ≠ 1 := by omega
  simp [guardProgram,shiftLabel,noStop]

private theorem shift_step (p : V19UniformWordMachine.Program) (c : Config p) :
    (guardProgram p).step (shiftConfig p c) = shiftTransition p (p.step c) := by
  unfold V19UniformWordMachine.Program.step
  simp only [shiftConfig,shift_slot]
  cases instr : p.table[c.label.val]'c.label.isLt with
  | halt => rfl
  | jump next => rfl
  | push stack bit next => rfl
  | emit bit next => rfl
  | pop stack empty zero one =>
    change (match c.cells[stack.val]'stack.isLt with
      | [] => (Transition.advance (P := guardProgram p) ⟨shiftLabel p empty,c.cells⟩ none)
      | b::rest => .advance ⟨if b then shiftLabel p one else shiftLabel p zero,
          c.cells.set stack.val rest stack.isLt⟩ none) =
      shiftTransition p (match c.cells[stack.val]'stack.isLt with
      | [] => .advance ⟨empty,c.cells⟩ none
      | b::rest => .advance ⟨if b then one else zero,c.cells.set stack.val rest stack.isLt⟩ none)
    cases c.cells[stack.val]'stack.isLt with
    | nil => rfl
    | cons b rest => cases b <;> rfl

private theorem shift_eval (p : V19UniformWordMachine.Program) (fuel : ℕ) (c : Config p) :
    (guardProgram p).eval fuel (shiftConfig p c) = p.eval fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [V19UniformWordMachine.Program.eval,shift_step,V19UniformWordMachine.Program.eval]
    cases e : p.step c with
    | halt => rfl
    | advance next bit => simp only [shiftTransition,ih]

private theorem guard_true_head (p : V19UniformWordMachine.Program) (tail : Message) :
    (guardProgram p).step ((guardProgram p).start (true::tail)) =
      .advance (shiftConfig p (p.start tail)) none := by
  have cells : ((guardProgram p).start (true::tail)).cells.set 0 tail (by simp [guardProgram]) =
      (p.start tail).cells := by
    let bank (word : Message) : Vector (List Bool) (p.extraStacks+1) :=
      Vector.ofFn (fun i => if i = 0 then word else [])
    change (bank (true::tail)).set 0 tail (Nat.zero_lt_succ _) = bank tail
    apply Vector.ext
    intro i hi
    by_cases first : i=0
    · subst i
      rw [Vector.getElem_set_self]
      simp [bank]
    · rw [Vector.getElem_set_ne (Nat.zero_lt_succ _) hi (Ne.symm first)]
      have off : (⟨i,hi⟩ : Fin (p.extraStacks+1)) ≠ 0 := fun e => first (congrArg Fin.val e)
      simp only [bank,Vector.getElem_ofFn,off,ite_false]
  have next : (guardProgram p).step ((guardProgram p).start (true::tail)) =
      .advance ⟨shiftLabel p 0,((guardProgram p).start (true::tail)).cells.set 0 tail (by simp [guardProgram])⟩ none := by
    simp [V19UniformWordMachine.Program.step,V19UniformWordMachine.Program.start,guardProgram]
  rw [next,cells]
  rfl

/-- A valid observer input costs one guard step, followed by the original
finite table with the remaining fuel and exactly the original payload. -/
theorem guard_run_true (p : V19UniformWordMachine.Program) (fuel : ℕ) (input : Message) :
    (guardProgram p).run (fuel+1) (true::input) = (p.run fuel input).map (Result.prepend none) := by
  unfold V19UniformWordMachine.Program.run
  rw [V19UniformWordMachine.Program.eval,guard_true_head]
  change ((guardProgram p).eval fuel (shiftConfig p (p.start input))).map _ = _
  rw [shift_eval]

end Guard

section Physical

private def noGate (d : ℕ) : Word d d := ⟨0,
  ⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,[]⟩

private def fromBlock (p : ℕ) (b : V19GateStream.Block) (fit : p ≤ b.qubits) : Word (2^p) (2^p) :=
  let e := b.qubits-p
  let dims : 2^b.qubits = 2^p*2^e := by rw [← pow_add,Nat.add_sub_of_le fit]
  ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    dims ▸ b.forward⟩

private def wordSize {d : ℕ} (w : Word d d) : ℕ := w.env + w.gates.length

private theorem changeSize {d e : ℕ} (h : d=e) (w : Word d d) :
    wordSize (h ▸ w : Word e e) = wordSize w := by subst e; rfl

private theorem castLength {d e : ℕ} (h : d=e) (w : List (Step V19FiniteGateSet.gates d)) :
    (h ▸ w : List (Step V19FiniteGateSet.gates e)).length = w.length := by subst e; rfl

private theorem fromBlock_length (p : ℕ) (b : V19GateStream.Block) (fit : p ≤ b.qubits) :
    (fromBlock p b fit).gates.length = b.forward.length := castLength ..

private theorem fromBlock_size (p : ℕ) (b : V19GateStream.Block) (fit : p ≤ b.qubits) :
    wordSize (fromBlock p b fit) = b.qubits-p+b.forward.length := by
  exact congrArg (fun len => (b.qubits-p)+len) (fromBlock_length p b fit)

/-- Adaptive execution keeps the existing private register. The decoded
width beyond it is the newly initialized measured environment. -/
def adaptive (H : Hardware) (n d : ℕ) (query : Message) : Option (Word d d) := do
  let r ← H.gates.run n query
  let b ← (V19GateStream.decodeMetered r.output).1
  let p := Nat.clog 2 d
  if dim : 2^p = d then
    if fit : p ≤ b.qubits then some (dim ▸ fromBlock p b fit) else none
  else none

theorem adaptive_size (H : Hardware) (n d : ℕ) (query : Message) {W : Word d d}
    (loaded : adaptive H n d query = some W) : W.env + W.gates.length ≤ H.gates.fuel n := by
  unfold adaptive at loaded
  cases ran : H.gates.run n query with
  | none => simp [ran] at loaded
  | some r =>
    cases read : V19GateStream.decode r.output with
    | none => simp [ran,read] at loaded
    | some b =>
      by_cases dim : 2^Nat.clog 2 d = d
      · by_cases fit : Nat.clog 2 d ≤ b.qubits
        · simp [ran,read,dim,fit] at loaded
          subst W
          change wordSize (dim ▸ fromBlock (Nat.clog 2 d) b fit : Word d d) ≤ _
          rw [changeSize,fromBlock_size]
          have width := V19GateStream.decode_size read
          have clock := H.gates.run_bounds ran
          unfold V19GateStream.Block.size at width
          omega
        · simp [ran,read,dim,fit] at loaded
      · simp [ran,dim] at loaded

structure SourceWord where
  memoryBits : ℕ
  word : Word (2^memoryBits) (2^memoryBits)

private def SourceWord.size (S : SourceWord) : ℕ := S.memoryBits + S.word.env + S.word.gates.length

/-- At the source the program first emits the private-register width in
unary. The following addressed block determines the total width. -/
def sourceLoad (H : Hardware) (n : ℕ) : Option SourceWord := do
  let r ← H.gates.run n (Query.source n).encode
  let (p,rest) ← GraphWire.readUnary r.output
  let b ← (V19GateStream.decodeMetered rest).1
  if fit : p ≤ b.qubits then some ⟨p,fromBlock p b fit⟩ else none

private theorem unary_tail {data tail : Message} {p : ℕ} (read : GraphWire.readUnary data = some (p,tail)) :
    tail.length ≤ data.length := by
  induction data generalizing p tail with
  | nil => simp [GraphWire.readUnary] at read
  | cons tag rest ih =>
    cases tag with
    | false => simp [GraphWire.readUnary] at read; obtain ⟨rfl,rfl⟩ := read; simp
    | true =>
      cases next : GraphWire.readUnary rest with
      | none => simp [GraphWire.readUnary,next] at read
      | some pair =>
        obtain ⟨k,left⟩ := pair
        simp [GraphWire.readUnary,next] at read
        obtain ⟨rfl,rfl⟩ := read
        exact (ih next).trans (Nat.le_succ _)

theorem sourceLoad_size (H : Hardware) (n : ℕ) {s : SourceWord} (loaded : sourceLoad H n = some s) :
    s.memoryBits + s.word.env + s.word.gates.length ≤ H.gates.fuel n := by
  unfold sourceLoad at loaded
  cases ran : H.gates.run n (Query.source n).encode with
  | none => simp [ran] at loaded
  | some r =>
    cases count : GraphWire.readUnary r.output with
    | none => simp [ran,count] at loaded
    | some pair =>
      obtain ⟨p,tail⟩ := pair
      cases read : V19GateStream.decode tail with
      | none => simp [ran,count,read] at loaded
      | some b =>
        by_cases fit : p ≤ b.qubits
        · simp [ran,count,read,fit] at loaded
          subst s
          have width := V19GateStream.decode_size read
          have suffix := unary_tail count
          have clock := H.gates.run_bounds ran
          unfold V19GateStream.Block.size at width
          have response := fromBlock_size p b fit
          change p + (fromBlock p b fit).env + (fromBlock p b fit).gates.length ≤ _
          change (b.qubits-p) + (fromBlock p b fit).gates.length = _ at response
          change p + (b.qubits-p) + (fromBlock p b fit).gates.length ≤ _
          omega
        · simp [ran,count,read,fit] at loaded

def sourcePhysical (H : Hardware) (n : ℕ) : SourceWord := (sourceLoad H n).getD ⟨0,noGate 1⟩

theorem sourcePhysical_size (H : Hardware) (n : ℕ) :
    let s := sourcePhysical H n
    s.memoryBits + s.word.env + s.word.gates.length ≤ H.gates.fuel n := by
  change (sourcePhysical H n).size ≤ _
  unfold sourcePhysical
  cases h : sourceLoad H n with
  | none => change 0 ≤ _; omega
  | some s => exact sourceLoad_size H n h

def adaptivePhysical (H : Hardware) (n d : ℕ) (q : Query) : Word d d × Message :=
  match adaptive H n d q.encode with
  | some w => (w,true::q.encode)
  | none => (noGate d,[false])

theorem adaptivePhysical_size (H : Hardware) (n d : ℕ) (q : Query) :
    let w := (adaptivePhysical H n d q).1
    w.env + w.gates.length ≤ H.gates.fuel n := by
  change wordSize (adaptivePhysical H n d q).1 ≤ _
  unfold adaptivePhysical
  cases h : adaptive H n d q.encode with
  | none => change 0 ≤ _; omega
  | some w => exact adaptive_size H n d q.encode h

theorem adaptivePhysical_abort (H : Hardware) (n d : ℕ) (q : Query)
    (failed : adaptive H n d q.encode = none) (ρ : State d) :
    let W := adaptivePhysical H n d q
    (W.1.send (guarded H.observer) n W.2).run ρ = PMF.pure none := by
  have selected : adaptivePhysical H n d q = (noGate d,[false]) := by simp [adaptivePhysical,failed]
  change ((adaptivePhysical H n d q).1.send (guarded H.observer) n (adaptivePhysical H n d q).2).run ρ = _
  rw [selected]
  have abort (i : Fin (2^(noGate d).env)) : V19SharedOpening.report (guarded H.observer) n [false] i = none := by
    unfold V19SharedOpening.report
    change decodeReport (observe (guarded H.observer) n (false::_)).val = none
    rw [guarded_false]
    rfl
  rw [Word.send_law]
  simp only [abort,Option.map_none]
  exact PMF.bind_const _ _

end Physical

noncomputable section

/-- Falsity is the only semantic admission proof. This proof concerns the
actual measured source, including the designated zero-register fallback. -/
structure Program (R : Relation) extends Hardware where
  falseOnSupport : ∀ n,
    let s := sourcePhysical toHardware n
    let measured := sourceWord s.word (guarded observer) n (true::(Query.source n).encode)
    ∀ i ∈ (SourceStopExecution.Quantum.law measured.instrument (blankState 0)).support,
      ¬ HasWitness R (V19NPGenerator.statement (measured.report i))

def Program.source (A : Program R) (n : ℕ) : Source R (guarded A.observer) n where
  memory := 2^(sourcePhysical A.toHardware n).memoryBits
  blank := 0
  word := (sourcePhysical A.toHardware n).word
  query := true::(Query.source n).encode
  falseOnSupport := A.falseOnSupport n

def Program.graph (A : Program R) : GraphProgram R where
  observer := guarded A.observer
  source := A.source
  startQuery n x G := true::(Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  send _P n x G d j e earlier t c :=
    adaptivePhysical A.toHardware n d (.send n ⟨x,G,j,earlier,c,d⟩ e t)
  answer _P n x G d j t b c :=
    adaptivePhysical A.toHardware n d (.answer n ⟨x,G,j,t,c,d⟩ b)

/-- Restrict all programs to the image of the single finite-machine
semantics above. Execution is the existing measured graph experiment. -/
def uniformFamily (R : Relation) : Family R where
  Program := Program R
  Control _ _ := Message
  generate A n := (graphFamily R).generate A.graph n
  start A n := (graphFamily R).start A.graph n
  circuits A := (graphFamily R).circuits A.graph

def uniformGenerators (A : (uniformFamily R).Program) (n : ℕ) : V19NPGenerator.Generator R :=
  graphGenerators A.graph n

theorem uniformGenerator_polynomial (A : (uniformFamily R).Program) :
    ∃ C k : ℕ, ∀ n, (uniformGenerators A n).width ≤ C*(n+1)^k := graphGenerator_polynomial A.graph

theorem uniformGenerator_sourceBits (A : (uniformFamily R).Program) (n : ℕ) :
    let s := sourcePhysical A.toHardware n
    s.memoryBits + s.word.env + s.word.gates.length ≤ A.gates.fuel n := sourcePhysical_size A.toHardware n

section Capacity

open V19SharedOpeningCapacity

variable {K : ReductionModel} {D : WitnessPreservingReduction K R} {d : ℕ → ℕ}
  {F : NativeTargetHash.Family} (key : V19Grid.KeyWire F) (f : FunctionFamily d)

def uniformWidths (A : Program R) (n receiverWidth : ℕ) : V19NPEncodedProgram.Widths Message :=
  widths A.graph n receiverWidth

theorem uniformCodecBounds (A : Program R) (n receiverWidth : ℕ)
    (receiver : let P := V19PublicTheorem.protocol key f
      ∀ r t m, V19NPCodecBounds.Fits (uniformWidths A n receiverWidth).message t →
        m.length ≤ (uniformWidths A n receiverWidth).message → (P.reply n r t m).length ≤ receiverWidth) :
    V19NPEncodedProgram.Bounds (uniformFamily R) D uniformGenerators key f A n (uniformWidths A n receiverWidth) := by
  obtain ⟨⟨wire⟩,⟨controls⟩⟩ := codecBounds D key f A.graph n receiverWidth receiver
  exact ⟨⟨⟨wire.send,wire.reply⟩⟩,⟨⟨controls.start,controls.send,controls.answer⟩⟩⟩

def uniformWorkspace (A : Program R) (n : ℕ) : V19NPBinarySender.Workspace (uniformFamily R) uniformGenerators A n :=
  let source := sourcePhysical A.toHardware n
  ⟨source.memoryBits+A.gates.fuel n+3,source.memoryBits,le_rfl⟩

theorem uniformWorkspace_limit (A : Program R) (n : ℕ) :
    (uniformWorkspace A n).responseBits ≤ 2*A.gates.fuel n+3 := by
  have sz := sourcePhysical_size A.toHardware n
  change (sourcePhysical A.toHardware n).memoryBits+A.gates.fuel n+3 ≤ _
  omega

theorem uniformAnswer_environment (A : Program R) (P : BitProtocol) (n : ℕ) (r : Row Message) (b : Bool) :
    answerEnv A.graph P n r b ≤ A.gates.fuel n := by
  have count := adaptivePhysical_size A.toHardware n r.dim (.answer n r b)
  exact (Nat.le_add_right _ _).trans count

/-- The actual finite gate program also fixes the reached-leaf dimension.
Only the independently specified honest receiver width enters the row codec. -/
theorem uniformReachedFits (A : Program R) (n : ℕ) (W : V19NPEncodedProgram.Widths Message) :
    V19NPBinarySender.ReachedFits (uniformFamily R) D uniformGenerators uniformGenerator_polynomial
      key f A n W (uniformWorkspace A n) := by
  intro r reached admitted
  let P := V19PublicTheorem.protocol key f
  let p := (sourcePhysical A.toHardware n).memoryBits
  let T := V19NPRowRegister.bounded (V19NPRowCodec.address W.codec)
    (V19NPEncodedProgram.rowWidth (uniformFamily R) D uniformGenerators uniformGenerator_polynomial key f A n W)
  have dim : r.dim ≤ 2^p := by
    obtain ⟨sample,generated,j,_,t,start,stop,committed,row⟩ :=
      V19NPCodecBounds.original_commit (uniformFamily R) D A P n uniformGenerators r reached
    have source := V19NPEncodedProgram.generated_dimension (uniformGenerators A n) sample generated
    exact le_of_eq ((congrArg V19NPReachableRows.Row.dim row).trans source)
  exact rowWorkspace_le A.graph P n T ⟨r,admitted⟩ p (A.gates.fuel n) dim
    (uniformAnswer_environment A P n r)

end Capacity

section Soundness

variable {K : ReductionModel} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  {G H : GateSet} {Code : Type}
  (observer : Code → Machine) (describe : BitProtocol → Code → ℕ → Opening G H)

/-- Soundness against the concrete constant-program prover class, given
physical synthesis of the reduction's opening program and commitment binding
for the same fixed-observer interpreter. -/
theorem sound_of_compiled
    (compiled : V19SharedOpening.Compilation D (uniformFamily R) uniformGenerators uniformGenerator_polynomial
      key f (fixedObserverDescription observer describe))
    (efficient : BitProtocol → Prop) (correct : PerfectlyCorrect (V19PublicTheorem.protocol key f))
    (binding : CollapseBinding ((fixedObserverInterpreter observer describe).semantics efficient
      (V19UniformPublicStop.live key f)).execution (V19PublicTheorem.protocol key f)) (A : Program R) :
    Negligible (fun n => ((V19NPGenerator.install (uniformFamily R) uniformGenerators).machines.falseRuns
      WireSoundness.verifier).experiment D (V19PublicTheorem.protocol key f) A n true) := by
  let certificate := compiled.toGateOpening D (uniformFamily R) uniformGenerators uniformGenerator_polynomial
    key f (fixedObserverDescription observer describe)
  exact (certificate.realization D (uniformFamily R) uniformGenerators uniformGenerator_polynomial
    (fixedObserverInterpreter observer describe) key f G H).sound efficient correct binding A

end Soundness

end
end OwfCommit.V19SharedOpeningProgram
