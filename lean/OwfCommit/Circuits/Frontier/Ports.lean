import OwfCommit.Circuits.Frontier.Channels
import OwfCommit.Circuits.GateLists.Layer

/-!
# Interactive gate packets interpreted by CSLib Frontier

The two parsers share the binary framing of RawBlock. All three lists are
validated with the external placed-gate parser before applying the forward
part of a packet. A bad address anywhere rejects the packet. The private
input is extended by zero qubits, and only these new wires are measured.
-/
namespace OwfCommit.FrontierCircuit.Ports

open Cslib.Quantum (Circuit)
open FiniteGateSet (RawStep decodeStep)
open GateStream (RawBlock Block decodeRaw)
open CircuitModel (Port Preparation)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

structure Packet where
  wires : ℕ
  forward : Circuit wires
  matchPhase : Circuit wires
  zeroPhase : Circuit wires

def Packet.size (C : Packet) :=
  C.wires + C.forward.length + C.matchPhase.length + C.zeroPhase.length

def validate (b : RawBlock) : Option Packet := do
  let a ← b.forward.mapM (read b.qubits)
  let m ← b.matchPhase.mapM (read b.qubits)
  let z ← b.zeroPhase.mapM (read b.qubits)
  return ⟨b.qubits,a,m,z⟩

def parse (w : Message) := (decodeRaw w).bind validate

def ofBlock (b : Block) : Packet :=
  ⟨b.qubits,interpret b.forward,interpret b.matchPhase,interpret b.zeroPhase⟩

theorem size (b : Block) : (ofBlock b).size = b.size := by
  simp only [ofBlock,Packet.size,interpret_length,Block.size]

theorem checked (q : ℕ) (w : List RawStep) :
    w.mapM (read q) = (w.mapM (decodeStep q)).map interpret := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.mapM_cons,List.mapM_cons,read_eq,ih]
    cases decodeStep q a <;> cases w.mapM (decodeStep q) <;> rfl

theorem validate_eq (b : RawBlock) :
    validate b = (GateStream.validate b).map ofBlock := by
  simp only [validate,GateStream.validate,checked]
  cases b.forward.mapM (decodeStep b.qubits) <;>
    cases b.matchPhase.mapM (decodeStep b.qubits) <;>
      cases b.zeroPhase.mapM (decodeStep b.qubits) <;> rfl

theorem parse_eq (w : Message) : parse w = (GateStream.decode w).map ofBlock := by
  rw [parse,GateStream.decode]
  cases decodeRaw w with
  | none => rfl
  | some b => exact validate_eq b

theorem bounds {w : Message} {C : Packet} (h : parse w = some C) :
    C.size ≤ w.length ∧ Circuit.IsOver alphabet C.forward ∧
      Circuit.IsOver alphabet C.matchPhase ∧ Circuit.IsOver alphabet C.zeroPhase := by
  rw [parse_eq] at h
  obtain ⟨b,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨(size b).trans_le (GateStream.decode_size ok),isOver _,isOver _,isOver _⟩

def unitary {q : ℕ} (C : Circuit q) : Matrix.unitaryGroup (Fin (2^q)) ℂ :=
  ⟨operator C,Matrix.submatrix_equiv_mem_unitary.mpr (Circuit.matrix C).property⟩

def attach (p : ℕ) (C : Packet) (fit : p ≤ C.wires) : Port (2^p) :=
  let e := C.wires-p
  let h : 2^C.wires = 2^p * 2^e := by rw [← pow_add,Nat.add_sub_of_le fit]
  ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ a => congrArg Prod.fst (finProdFinEquiv.injective a)⟩,
    h ▸ unitary C.forward⟩

theorem attach_eq (Q p : ℕ) (b : Block) (fit : p ≤ b.qubits) (room : b.size ≤ Q) :
    attach p (ofBlock b) fit = CircuitModel.install Q p b fit room := by
  have eq : unitary (interpret b.forward) = MeasuredGateError.wordUnitary b.forward :=
    Subtype.ext (operator_eq b.forward)
  simp only [attach,ofBlock,CircuitModel.install,CircuitModel.active_eq,eq]

def boot (Q : ℕ) (packet : Option Message) : Preparation :=
  let s : Option Preparation := do
    let v ← packet
    let (p,w) ← GraphWire.readUnary v
    let C ← parse w
    if fit : p ≤ C.wires then
      if C.size ≤ Q then some ⟨p,attach p C fit⟩ else none
    else none
  s.getD ⟨0,Port.idle 1⟩

def call (Q d : ℕ) (packet : Option Message) : Option (Port d) := do
  let w ← packet
  let C ← parse w
  let p := Nat.clog 2 d
  if dim : 2^p = d then
    if fit : p ≤ C.wires then
      if C.size ≤ Q then some (dim ▸ attach p C fit) else none
    else none
  else none

theorem boot_eq (Q : ℕ) (packet : Option Message) :
    boot Q packet = CircuitModel.boot Q packet := by
  cases packet with
  | none => rfl
  | some v =>
    simp only [boot,CircuitModel.boot,Option.bind_eq_bind,Option.bind_some]
    cases h : GraphWire.readUnary v with
    | none => rfl
    | some pair =>
      obtain ⟨p,w⟩ := pair
      simp only [Option.bind_some,parse_eq]
      cases GateStream.decode w with
      | none => rfl
      | some b =>
        by_cases fit : p ≤ b.qubits
        · by_cases room : b.size ≤ Q
          · simp only [Option.map_some,Option.bind_some,size,show (ofBlock b).wires = b.qubits from rfl,
              dite_eq_left fit,ite_eq_left room,dite_eq_left room,attach_eq Q p b fit room]
          · simp only [Option.map_some,Option.bind_some,size,show (ofBlock b).wires = b.qubits from rfl,
              dite_eq_left fit,ite_eq_right room,dite_eq_right room]
        · simp only [Option.map_some,Option.bind_some,show (ofBlock b).wires = b.qubits from rfl,
            dite_eq_right fit]

theorem call_eq (Q d : ℕ) (packet : Option Message) :
    call Q d packet = CircuitModel.call Q d packet := by
  cases packet with
  | none => rfl
  | some w =>
    simp only [call,CircuitModel.call,Option.bind_eq_bind,Option.bind_some,parse_eq]
    cases GateStream.decode w with
    | none => rfl
    | some b =>
      by_cases dim : 2^(Nat.clog 2 d) = d
      · by_cases fit : Nat.clog 2 d ≤ b.qubits
        · by_cases room : b.size ≤ Q
          · simp only [Option.map_some,Option.bind_some,size,show (ofBlock b).wires = b.qubits from rfl,
              dite_eq_left dim,dite_eq_left fit,ite_eq_left room,dite_eq_left room,
              attach_eq Q _ b fit room]
          · simp only [Option.map_some,Option.bind_some,size,show (ofBlock b).wires = b.qubits from rfl,
              dite_eq_left dim,dite_eq_left fit,ite_eq_right room,dite_eq_right room]
        · simp only [Option.map_some,Option.bind_some,show (ofBlock b).wires = b.qubits from rfl,
            dite_eq_left dim,dite_eq_right fit]
      · simp only [Option.map_some,Option.bind_some,dite_eq_right dim]

end
end OwfCommit.FrontierCircuit.Ports
