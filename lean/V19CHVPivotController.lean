import V19InputSizedController
import V19CHVPivotColumnsAddress

/-! Connect the actual sender observer and gate table at the two native
pivot exchanges. The controller's data is the first fine outcome. -/
namespace OwfCommit.V19CHVPivotController

open ClassicalInteraction NativeSenderOpening ProverInstruments SimulatorCost V19FiniteGateSet
open V19CHVWireOracle V19SharedOpening V19UniformWordMachine V19NPRowCodec
open V19ReversibleTransducer V19ReversibleTransducerIO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19InputSizedVerifier.observe_value from V19InputSizedVerifier
open private OwfCommit.V19SharedOpeningProgram.fromBlock OwfCommit.V19SharedOpeningProgram.noGate
  from V19SharedOpeningProgram
open private OwfCommit.V19UniformSender.Query.payload from V19UniformSender

abbrev output (result : Option Result) : Message := (result.map Result.output).getD []

/-- On a blank prompt the report's entire remaining suffix is the
next private control. Refusal, timeout and nonempty messages all abort. -/
def blankControl : Message → Option Message
  | true::false::rest => some rest
  | _ => none

theorem blankControl_eq (word : Message) :
    blankControl word = (decodeReport word).bind fun (m,c) => if m.isEmpty then some c else none := by
  rcases word with _ | ⟨tag, tail⟩
  · rfl
  cases tag
  · rfl
  rcases tail with _ | ⟨head, tail⟩
  · rfl
  cases head
  · rfl
  rcases tail with _ | ⟨b,tail⟩
  · rfl
  rcases h : reportFields tail with _ | ⟨m,c⟩ <;> simp [blankControl,decodeReport,reportFields,h]

noncomputable abbrev registered (P : BitProtocol) (u : V19UniformSender.Program) (n : ℕ) :=
  V19UniformSender.interpreter.circuit P u n

def observerQuery (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) (a : ℕ) :
    Message :=
  (V19UniformSender.operation u n (.send n j t c)).2 ++ encodeNat a

def observed (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : ℕ) : Option Result :=
  V19InputSizedController.read (V19UniformSender.observer u) n (observerQuery u n j t c a)

theorem observed_report (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript)
    (c : Message) (a : Fin ((registered P u n).send j t c).outcomes) :
    decodeReport (output (observed u n j t c a.val)) =
      ((registered P u n).send j t c).report a := by
  rw [observed,V19InputSizedController.read_eq]
  exact congrArg decodeReport (OwfCommit.V19InputSizedVerifier.observe_value
    (V19UniformSender.observer u) n (observerQuery u n j t c a.val)).symm

def extendHistory (t : Transcript) (row : Message) : Transcript := t ++ [([],row)]

def nextQuery (n j : ℕ) (t : Transcript) (row : Message) (live : Bool)
    (report : Option Result) : Option V19UniformSender.Query :=
  if live then
    (blankControl (output report)).map (.send n (j+1) (extendHistory t row))
  else none

/-- There is a second table call exactly when the first native pivot
exchange reports a live blank prompt. Its query uses the actual control. -/
theorem nextQuery_native (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message)
    (a : ((V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).Path)) :
    nextQuery n j q.1 row (live (extendHistory q.1 row)) (observed u n j q.1 q.2 a.val) =
      ((V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).report a).map
        (fun (_,mid) => .send n (j+1) mid.1 mid.2) := by
  unfold nextQuery
  rw [blankControl_eq,observed_report P u n j q.1 q.2 a]
  change _ = (((registered P u n).send j q.1 q.2).report a |>.bind fun (m,c) =>
    if m.isEmpty && live (q.1 ++ [(m,row)]) then some (m,q.1 ++ [(m,row)],c) else none).map _
  rcases h : ((registered P u n).send j q.1 q.2).report a with _ | ⟨m,c⟩
  · cases live (extendHistory q.1 row) <;> rfl
  · cases m
    · cases h : live (extendHistory q.1 row) <;> simp [extendHistory] at h ⊢ <;> simp [h]
    · cases live (extendHistory q.1 row) <;> rfl

/-- Totalize the gate table input on a dead branch. Its result on that
branch is never released as a sender word. -/
def queryBytes (q : Option V19UniformSender.Query) : Message := (q.map V19UniformSender.Query.encode).getD []

def controlledResult (u : V19UniformSender.Program) (n : ℕ) (q : Option V19UniformSender.Query) : Option Result :=
  if q.isSome then V19InputSizedController.read u.gates n (queryBytes q) else none

def loadResult (d : ℕ) (result : Option Result) : Option (Word d d) := do
  let out ← result
  let b ← (V19GateStream.decodeMetered out.output).1
  let p := Nat.clog 2 d
  if h : 2^p = d then
    if fits : p ≤ b.qubits then some (h ▸ OwfCommit.V19SharedOpeningProgram.fromBlock p b fits) else none
  else none

/-- Loading the controller's result applies exactly the original gate,
opcode and memory-width checks. A declined query loads no word. -/
theorem loadResult_native (u : V19UniformSender.Program) (n : ℕ) (q : Option V19UniformSender.Query) :
    loadResult (V19UniformSender.memory u n) (controlledResult u n q) =
      q.bind (fun k => V19SharedOpeningProgram.adaptive u n (V19UniformSender.memory u n) k.encode) := by
  cases q
  · rfl
  · simp only [controlledResult,queryBytes,Option.isSome_some,ite_true,Option.map_some,Option.getD_some,
      V19InputSizedController.read_eq,Option.bind_some,loadResult,V19SharedOpeningProgram.adaptive]

/-- The next guarded observer receives the same live request and exact
second fine outcome. Failed parsing selects the original false guard. -/
def nextObserverQuery (u : V19UniformSender.Program) (n : ℕ)
    (q : Option V19UniformSender.Query) (a : ℕ) : Option Message :=
  q.map fun k =>
    let ok := (loadResult (V19UniformSender.memory u n) (controlledResult u n q)).isSome
    (if ok then true::k.encode else [false]) ++ encodeNat a

theorem nextObserverQuery_native (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript)
    (c : Message) (a : ℕ) :
    nextObserverQuery u n (some (.send n j t c)) a = some (observerQuery u n j t c a) := by
  unfold nextObserverQuery
  rw [loadResult_native]
  simp only [Option.map_some,Option.bind_some]
  let reply := V19SharedOpeningProgram.adaptive u n (V19UniformSender.memory u n)
    (V19UniformSender.Query.send n j t c).encode
  have casesReply : reply = none ∨ ∃ w, reply = some w := by cases reply <;> simp
  rcases casesReply with h | ⟨w,h⟩ <;>
    simp [reply] at h <;> simp [observerQuery,V19UniformSender.operation,h]

/-- The variable part after a live prompt is a single framed control.
Everything before it depends only on public protocol parameters and the
current triangular row. -/
def nextPrefix (n j : ℕ) (t : Transcript) (row : Message) : Message :=
  false :: true :: false :: (encodeNat (j+1) ++ V19GateStream.unary n ++ encodeTranscript (extendHistory t row))

theorem nextPrefix_encode (n j : ℕ) (t : Transcript) (row c : Message) :
    (V19UniformSender.Query.send n (j+1) (extendHistory t row) c).encode =
      nextPrefix n j t row ++ GraphWire.frame c := by
  simp [V19UniformSender.Query.encode,OwfCommit.V19UniformSender.Query.payload,nextPrefix,List.append_assoc]

theorem nextQuery_bytes (n j : ℕ) (t : Transcript) (row : Message) (live : Bool) (r : Option Result) :
    queryBytes (nextQuery n j t row live r) =
      if live then ((blankControl (output r)).map (fun c => nextPrefix n j t row ++ GraphWire.frame c)).getD []
      else [] := by
  cases live
  · rfl
  · cases h : blankControl (output r)
    · simp [queryBytes,nextQuery,h]
    · simp [queryBytes,nextQuery,h,nextPrefix_encode]

/-- An invalid word on an enabled call uses the registered identity
operation. An absent call has no second environment or word. -/
def chooseWord (u : V19UniformSender.Program) (n : ℕ) (q : Option V19UniformSender.Query) :
    Option (Word (V19UniformSender.memory u n) (V19UniformSender.memory u n)) :=
  q.map fun _ =>
    (loadResult (V19UniformSender.memory u n) (controlledResult u n q)).getD
      (OwfCommit.V19SharedOpeningProgram.noGate _)

theorem chooseWord_native (u : V19UniformSender.Program) (n : ℕ) (q : Option V19UniformSender.Query) :
    chooseWord u n q = q.map (fun k => (V19UniformSender.operation u n k).1) := by
  unfold chooseWord
  rw [loadResult_native]
  rcases q with _ | k
  · rfl
  · simp only [Option.map_some,Option.bind_some,V19UniformSender.operation]
    cases V19SharedOpeningProgram.adaptive u n (V19UniformSender.memory u n) k.encode <;> rfl

def nextRequest (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message)
    (a : (V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).Path) : Option V19UniformSender.Query :=
  nextQuery n j q.1 row (live (extendHistory q.1 row)) (observed u n j q.1 q.2 a.val)

/-- Read the actual second forward word on the addressed first outcome.
The equation includes the no-call case exactly. -/
theorem second_word (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message)
    (a : (V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).Path) :
    chooseWord u n (nextRequest P u n j live q row a) =
      ((V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).report a).map
        (fun (_,mid) => (V19UniformSender.operation u n (.send n (j+1) mid.1 mid.2)).1) := by
  rw [chooseWord_native,nextRequest,nextQuery_native,Option.map_map]
  rfl

theorem second_observer_bytes (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message)
    (a : (V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).Path) (b : ℕ) :
    nextObserverQuery u n (nextRequest P u n j live q row a) b =
      ((V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).report a).map
        (fun (_,mid) => observerQuery u n (j+1) mid.1 mid.2 b) := by
  rw [nextRequest,nextQuery_native]
  cases h : (V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).report a with
  | none => rfl
  | some out =>
    obtain ⟨_,mid⟩ := out
    exact nextObserverQuery_native u n (j+1) mid.1 mid.2 b

section Coherent

open scoped BigOperators

variable (M : Machine) (n : ℕ)

abbrev wireCount := qubits M.program (M.fuel n) (M.fuel n)
abbrev resultCount := resultWidth (M.fuel n+M.fuel n)

def registersFor (query : Message) (target : Bits (resultCount M n)) : Bits (wireCount M n) :=
  registers M.program (M.fuel n) (M.fuel n) (V19InputSizedController.queryPrefix M n query) target

/-- The clocked sender table writes the supplied executable stream law,
including timeout, on any superposition of request and reference values. -/
theorem runStream {I : Type*} [Fintype I] (ref : ℕ) (query : I → Message) (answer : I → Option Result)
    (reads : ∀ i, V19InputSizedController.read M n (query i) = answer i)
    (target : I → Bits (resultCount M n)) (reference : I → Fin (2^ref))
    (amplitude : I → ℂ) (out : Bits (wireCount M n)) (r : Fin (2^ref)) :
    let w := wireCount M n
    (∑ i, run (V19CHVStartupWirePadding.padWord ref (V19InputSizedController.word M n))
      (V19CHVStartupWirePadding.pairBasis w ref (basis w out,r))
      (V19CHVStartupWirePadding.pairBasis w ref (basis w (registersFor M n (query i) (target i)),reference i))
      * amplitude i) =
    ∑ i, if r = reference i ∧ out = registersFor M n (query i)
      (fun j => xor (target i j) (resultCode (M.fuel n+M.fuel n) (answer i) j))
      then amplitude i else 0 := by
  have equal (i : I) : M.run n (query i) = answer i := (V19InputSizedController.read_eq M n _).symm.trans (reads i)
  dsimp only [wireCount,registersFor]
  simpa only [equal] using
    V19InputSizedController.coherent M n ref query target reference amplitude out r

end Coherent

/-- All observer and gate requests use the same two fixed transducers.
The resources are independent of how many transcripts or fine outcomes
are in superposition. -/
theorem words_resources (u : V19UniformSender.Program) : ∃ c k : ℕ, ∀ n,
    (wireCount u.gates n + (V19InputSizedController.word u.gates n).length) +
      (wireCount (V19UniformSender.observer u) n +
        (V19InputSizedController.word (V19UniformSender.observer u) n).length) ≤ c*(n+1)^k := by
  obtain ⟨cG,kG,hG⟩ := V19InputSizedController.resources u.gates
  obtain ⟨cO,kO,hO⟩ := V19InputSizedController.resources (V19UniformSender.observer u)
  refine ⟨cG+cO,max kG kO,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hG n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))))
    ((hO n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))))

end OwfCommit.V19CHVPivotController
