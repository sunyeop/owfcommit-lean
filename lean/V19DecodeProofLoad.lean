import V19DecodeProofBlock
import V19GateStreamPaddingOpening
import V19RoutineProofTotal

/-! Run the actual clocked gate machine and recover the admitted register width and forward instructions. A timeout never supplies a block. -/
namespace OwfCommit.V19DecodeProofLoad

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def raw {d : ℕ} (s : Step gates d) : RawStep := ⟨s.1.command.raw,s.2⟩

def instructions {d : ℕ} (w : V19SharedOpening.Word d d) := w.gates.map raw

theorem cast_raw {a b : ℕ} (e : a = b) (s : List (Step gates a)) :
    (e ▸ s : List (Step gates b)).map raw = s.map raw := by subst b; rfl

theorem commands {d : ℕ} (L : Loaded d) : instructions L.word = L.block.raw.forward := by
  obtain ⟨dims,act⟩ := L.word_forward
  rw [instructions,act,cast_raw]
  rfl

def accept (p : ℕ) (v : Word) : Bool :=
  decide (v = V19GateStream.encode (candidate v) ∧ p ≤ (candidate v).qubits)

def choice (p : ℕ) (v : Word) : Option Block :=
  if accept p v then some (candidate v) else none

theorem choice_rule (p : ℕ) (v : Word) :
    choice p v = (V19GateStream.decode v).bind fun b => if p ≤ b.qubits then some b else none := by
  rw [choice,accept,V19DecodeProofBlock.result]
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    rw [ite_eq_left h.1,Option.bind_some,ite_eq_left h.2]
  · rename_i h
    split
    · rename_i eq
      rw [Option.bind_some,ite_eq_right (fun le => h ⟨eq,le⟩)]
    · rfl

theorem load_rule (H : Hardware) (n d : ℕ) (v : Word) (dim : 2^Nat.clog 2 d = d) :
    (load H n d v).map Loaded.block = choice (Nat.clog 2 d) (output (H.gates.run n v)) := by
  rw [choice_rule]
  cases h : H.gates.run n v with
  | none =>
    simp only [load,V19GateStreamPaddingOpening.loadBlock,h]
    rfl
  | some res =>
    cases e : V19GateStream.decode res.output with
    | none => simp [load,V19GateStreamPaddingOpening.loadBlock,h,e,output]
    | some b =>
      by_cases fit : Nat.clog 2 d ≤ b.qubits <;>
        simp [load,V19GateStreamPaddingOpening.loadBlock,h,e,output,dim,fit]

def enabled {d : ℕ} (w : Option (V19SharedOpening.Word d d)) := w.isSome
def env {d : ℕ} (w : Option (V19SharedOpening.Word d d)) := (w.map (·.env)).getD 0
def gatesOf {d : ℕ} (w : Option (V19SharedOpening.Word d d)) := (w.map instructions).getD []

theorem native_rule (H : Hardware) (n d : ℕ) (v : Word) (dim : 2^Nat.clog 2 d = d) :
    let w := adaptive H n d v
    let p := Nat.clog 2 d
    let y := output (H.gates.run n v)
    enabled w = accept p y ∧
      env w = (if accept p y then (candidate y).qubits-p else 0) ∧
      gatesOf w = (if accept p y then (candidate y).raw.forward else []) := by
  have h := load_rule H n d v dim
  unfold choice at h
  dsimp only
  rw [V19GateStreamPaddingOpening.adaptive_eq]
  cases L : load H n d v with
  | none =>
    rw [L] at h
    split at h <;> simp_all only [enabled,env,gatesOf,Option.map_none,Option.isSome_none,
      Option.getD_none,ite_true] <;> simp_all
  | some s =>
    rw [L,Option.map_some] at h
    split at h
    · rename_i ok
      have eq := Option.some.inj h
      simp [enabled,env,gatesOf,ok,commands,eq]
    · contradiction

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}

theorem check (input : Fits r u) (V : Computes r u v) (Q : Computes r u (digits q)) :
    Computes r u (fun x => [accept (q x) (v x)]) := by
  have B := V19DecodeProofBlock.fields input V
  have eq := words input V (B.bytes input)
  have le := V19RoutineProofPredicate.not input (natLt input B.qubits Q)
  apply (V19RoutineProofPredicate.and input eq le).output
  intro x
  simp [accept]

structure Description (r : X → ℕ) (u : X → Word) {d : X → ℕ}
    (w : ∀ x, Option (V19SharedOpening.Word (d x) (d x))) : Prop where
  ready : Computes r u (fun x => [enabled (w x)])
  space : Computes r u (digits fun x => env (w x))
  steps : Commands r u (fun x => gatesOf (w x))

theorem describe (H : Hardware) (input : Fits r u) (V : Computes r u v)
    (N : Computes r u (digits n)) {d : X → ℕ}
    (dim : ∀ x, 2^Nat.clog 2 (d x) = d x)
    (D : Computes r u (digits fun x => Nat.clog 2 (d x))) :
    Description r u (fun x => adaptive H (n x) (d x) (v x)) := by
  have y := (V19RoutineProofTotal.machine input H.gates V N).2.1
  have B := V19DecodeProofBlock.fields input y
  have ok := check input y D
  have rule := fun x => native_rule H (n x) (d x) (v x) (dim x)
  refine ⟨ok.output ?_,(byBit input ok (minus input B.qubits D) (number input 0)).output ?_,
    (byBit input ok B.forward (literal input [false])).output ?_⟩
  · intro x; rw [(rule x).1]
  · intro x; simp only [digits,(rule x).2.1,apply_ite ones]
  · intro x; simp only [(rule x).2.2,apply_ite (serial encodeStep)]; rfl

end OwfCommit.V19DecodeProofLoad
