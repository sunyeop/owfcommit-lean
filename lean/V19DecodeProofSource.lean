import V19DecodeProofLoad

/-! Generate the initial retained and measured register sizes and the exact source command list, including the no-gate fallback. -/
namespace OwfCommit.V19DecodeProofSource

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
open V19DecodeProofWalk (Steps Cursor piece next walk read)
open GraphWire (frame)
open V19DecodeProofList (Commands)
open V19DecodeProofBlock (candidate Fields)
open V19SharedOpeningProgram (Hardware adaptive)
open V19GateStreamPaddingOpening (load Loaded)
open V19RoutineProofTotal (output)
open V19SharedOpeningProgram (SourceWord sourcePhysical sourceLoad Query)
open V19DecodeProofLoad (instructions cast_raw accept)
open V19RoutineProofFrame (decompose read_all)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19SharedOpeningProgram.noGate
  OwfCommit.V19SharedOpeningProgram.fromBlock from V19SharedOpeningProgram

theorem unary_total (v : Word) :
    GraphWire.readUnary v = if leading v < v.length then some (leading v,after v) else none := by
  rcases decompose v with e|⟨t,e⟩
  · have len : v.length = leading v := by simpa [ones] using congrArg List.length e
    rw [ite_eq_right (by omega),e,read_all]
  · have general (n : ℕ) : GraphWire.readUnary (pack n t) =
        if leading (pack n t) < (pack n t).length then some (leading (pack n t),after (pack n t)) else none := by
      rw [leading_pack,V19DecodeProofField.after_pack,ite_eq_left (by rw [pack_len]; omega)]
      exact GraphWire.readUnary_prefix n t
    exact e.symm ▸ general (leading v)

def create (v : Word) : Option SourceWord := do
  let (p,t) ← GraphWire.readUnary v
  let b ← V19GateStream.decode t
  if fit : p ≤ b.qubits then some ⟨p,OwfCommit.V19SharedOpeningProgram.fromBlock p b fit⟩ else none

def init (H : Hardware) (n : ℕ) := output (H.gates.run n (Query.source n).encode)

theorem rule (H : Hardware) (n : ℕ) : sourceLoad H n = create (init H n) := by
  unfold init
  cases h : H.gates.run n (Query.source n).encode with
  | none => simp only [sourceLoad,h]; rfl
  | some res => simp [sourceLoad,h,create,output]

def allowed (v : Word) : Bool := decide (leading v < v.length) && accept (leading v) (after v)

def describe (s : SourceWord) := (s.memoryBits,s.word.env,instructions s.word)

theorem block_raw (p : ℕ) (b : Block) (fit : p ≤ b.qubits) :
    instructions (OwfCommit.V19SharedOpeningProgram.fromBlock p b fit) = b.raw.forward := by
  have dims : 2^b.qubits = 2^p*2^(b.qubits-p) := by rw [← pow_add,Nat.add_sub_of_le fit]
  exact cast_raw dims b.forward

theorem description (v : Word) :
    describe ((create v).getD ⟨0,OwfCommit.V19SharedOpeningProgram.noGate 1⟩) =
      if allowed v then (leading v,(candidate (after v)).qubits-leading v,
        (candidate (after v)).raw.forward) else (0,0,[]) := by
  unfold create
  rw [unary_total]
  unfold allowed accept
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i head
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [V19DecodeProofBlock.result]
    split
    · rename_i eq
      rw [Option.bind_some]
      split
      · rename_i fit
        rw [ite_eq_left ⟨head,eq,fit⟩]
        exact congrArg (fun w => (leading v,(candidate (after v)).qubits-leading v,w))
          (block_raw _ _ fit)
      · rename_i fit
        rw [ite_eq_right (fun h => fit h.2.2)]
        rfl
    · rename_i eq
      rw [ite_eq_right (fun h => eq h.2.1)]
      rfl
  · rename_i h
    rw [ite_eq_right (fun a => h a.1)]
    rfl

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}

theorem permitted (input : Fits r u) (V : Computes r u v) : Computes r u (fun x => [allowed (v x)]) := by
  have p := prefixLen input V
  exact V19HonestProofBits.both input (natLt input p (len input V))
    (V19DecodeProofLoad.check input (suffix input V) p)

theorem source (input : Fits r u) (H : Hardware) (N : Computes r u (digits n)) :
    let s := fun x => sourcePhysical H (n x)
    Computes r u (digits fun x => (s x).memoryBits) ∧
    Computes r u (digits fun x => (s x).word.env) ∧
    Commands r u (fun x => instructions (s x).word) := by
  have query : Computes r u (fun x => (Query.source (n x)).encode) :=
    cat input (literal input [false,false]) (unary input N)
  have v : Computes r u (fun x => init H (n x)) :=
    (V19RoutineProofTotal.machine input H.gates query N).2.1
  have ok := permitted input v
  have p := prefixLen input v
  have B := V19DecodeProofBlock.fields input (suffix input v)
  have h (x : X) : describe (sourcePhysical H (n x)) =
      if allowed (init H (n x)) then (leading (init H (n x)),
        (candidate (after (init H (n x)))).qubits-leading (init H (n x)),
        (candidate (after (init H (n x)))).raw.forward) else (0,0,[]) := by
    rw [sourcePhysical,rule]
    exact description _
  refine ⟨(byBit input ok p (number input 0)).output ?_,
    (byBit input ok (minus input B.qubits p) (number input 0)).output ?_,
    (byBit input ok B.forward (literal input [false])).output ?_⟩
  all_goals
    intro x
  · have e := congrArg (fun a => ones a.1) (h x).symm
    split at e <;> first | exact (ite_eq_left ‹_›).trans e | exact (ite_eq_right ‹_›).trans e
  · have e := congrArg (fun a => ones a.2.1) (h x).symm
    split at e <;> first | exact (ite_eq_left ‹_›).trans e | exact (ite_eq_right ‹_›).trans e
  · have e := congrArg (fun a => serial encodeStep a.2.2) (h x).symm
    split at e <;> first | exact (ite_eq_left ‹_›).trans e | exact (ite_eq_right ‹_›).trans e

end OwfCommit.V19DecodeProofSource
