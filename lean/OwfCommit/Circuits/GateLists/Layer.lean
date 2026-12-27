import OwfCommit.Circuits.Control.Control
import OwfCommit.Circuits.Simulation.Born
import OwfCommit.Circuits.Gates.GateStreamPaddingObservation

/-!
# One fixed array of classically switched gates per clock size

There are Q qubits and Q sweeps, including unused locations. A shorter
block acts on a prefix. We recover its operator by fixing spectators to
zero at the two ends. The entire operator on the wider space, including
all other spectator sectors, is proved as well.
-/
namespace OwfCommit.CircuitModel
open Matrix SimulatorCost FiniteGateSet CircuitGates CHVStartupWirePadding
open CircuitBorn (widen widen_length)
open UniformInverter (PhysicalStep)
open GateStream (Block)
open SharedOpeningProgram (Hardware sourcePhysical adaptive sourceLoad)
open UniformWordMachine (Result)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def array {q : ℕ} (Q t : ℕ) (hq : q ≤ Q) (L : List (PhysicalStep q)) : Circuit Q :=
  place t (widen L hq)

def pair {q Q : ℕ} (hq : q ≤ Q) (i : Fin (2^q)) (u : Fin (2^(Q-q))) : Fin (2^Q) :=
  Fin.cast (congrArg (2^·) (Nat.add_sub_of_le hq)) (pairBasis q (Q-q) (i,u))

theorem array_entry {q Q t : ℕ} (hq : q ≤ Q) (L : List (PhysicalStep q)) (ht : L.length ≤ t)
    (i j : Fin (2^q)) (u v : Fin (2^(Q-q))) :
    (array Q t hq L).matrix (pair hq i u) (pair hq j v) =
      if u = v then run L i j else 0 := by
  rw [array,place_matrix _ _ (by rwa [widen_length])]
  have aux (s : ℕ) (e : q+s = Q) (a b : Fin (2^s)) :
      run (e ▸ padWord s L : List (PhysicalStep Q))
        (Fin.cast (congrArg (2^·) e) (pairBasis q s (i,a)))
        (Fin.cast (congrArg (2^·) e) (pairBasis q s (j,b))) =
      if a = b then run L i j else 0 := by
    subst Q
    exact run_pad_entry s L i j a b
  exact aux (Q-q) (Nat.add_sub_of_le hq) u v

def crop {q Q : ℕ} (hq : q ≤ Q) (C : Circuit Q) : Operator (2^q) :=
  fun i j => C.matrix (pair hq i 0) (pair hq j 0)

theorem crop_array {q Q t : ℕ} (hq : q ≤ Q) (L : List (PhysicalStep q)) (ht : L.length ≤ t) :
    crop hq (array Q t hq L) = run L := by
  ext i j : 1
  rw [crop,array_entry hq L ht,ite_eq_left rfl]

def activeUnitary {q Q t : ℕ} (hq : q ≤ Q) (L : List (PhysicalStep q)) (ht : L.length ≤ t) :
    Matrix.unitaryGroup (Fin (2^q)) ℂ :=
  ⟨crop hq (array Q t hq L),by rw [crop_array hq L ht]; exact Matrix.mem_unitaryGroup_iff.mpr (run_unitary L)⟩

theorem active_eq {q Q t : ℕ} (hq : q ≤ Q) (L : List (PhysicalStep q)) (ht : L.length ≤ t) :
    activeUnitary hq L ht = MeasuredGateError.wordUnitary L :=
  Subtype.ext (crop_array hq L ht)

def install (Q p : ℕ) (b : Block) (fit : p ≤ b.qubits) (room : b.size ≤ Q) : Port (2^p) :=
  let e := b.qubits-p
  let h : 2^b.qubits = 2^p * 2^e := by rw [← pow_add,Nat.add_sub_of_le fit]
  let space : b.qubits ≤ Q := by unfold Block.size at room; omega
  let time : b.forward.length ≤ Q := by unfold Block.size at room; omega
  ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    h ▸ activeUnitary space b.forward time⟩

open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram

theorem install_eq (Q p : ℕ) (b : Block) (fit : p ≤ b.qubits) (room : b.size ≤ Q) :
    install Q p b fit room = physical (OwfCommit.SharedOpeningProgram.fromBlock p b fit) := by
  have cast {a c : ℕ} (h : a = c) (L : List (Step gates a)) :
      (h ▸ MeasuredGateError.wordUnitary L : Matrix.unitaryGroup (Fin c) ℂ) =
        MeasuredGateError.wordUnitary (h ▸ L : List (Step gates c)) := by subst c; rfl
  simp only [install,active_eq,cast,physical,OwfCommit.SharedOpeningProgram.fromBlock]

/-- A start packet is a unary memory width followed by the circuit stream.
A bad start is the zero-qubit start. -/
def boot (Q : ℕ) (packet : Option Message) : Preparation :=
  let s : Option Preparation := do
    let v ← packet
    let (p,tail) ← GraphWire.readUnary v
    let b ← GateStream.decode tail
    if fit : p ≤ b.qubits then
      if room : b.size ≤ Q then some ⟨p,install Q p b fit room⟩ else none
    else none
  s.getD ⟨0,Port.idle 1⟩

def call (Q d : ℕ) (packet : Option Message) : Option (Port d) := do
  let v ← packet
  let b ← GateStream.decode v
  let p := Nat.clog 2 d
  if dim : 2^p = d then
    if fit : p ≤ b.qubits then
      if room : b.size ≤ Q then some (dim ▸ install Q p b fit room) else none
    else none
  else none

def emitted (M : Hardware) (n : ℕ) (w : Message) :=
  (M.gates.run n w).map Result.output

private theorem cast_port {a c : ℕ} (h : a = c) (W : SharedOpening.Word a a) :
    (h ▸ physical W : Port c) = physical (h ▸ W) := by subst c; rfl

theorem call_machine (M : Hardware) (n d : ℕ) (w : Message) (Q : ℕ)
    (bound : ∀ v, emitted M n w = some v → v.length ≤ Q) :
    call Q d (emitted M n w) = (machine M).load n d w := by
  cases ran : M.gates.run n w with
  | none => simp [call,emitted,ran,machine,adaptive]
  | some out =>
    have width := bound out.output (by rw [emitted,ran]; rfl)
    cases read : GateStream.decode out.output with
    | none => simp [call,emitted,ran,machine,adaptive,read]
    | some b =>
      have room := (GateStream.decode_size read).trans width
      by_cases dim : 2^Nat.clog 2 d = d <;> by_cases fit : Nat.clog 2 d ≤ b.qubits <;>
        simp [call,emitted,ran,machine,adaptive,read,dim,fit,room,install_eq,cast_port]

open private OwfCommit.SharedOpeningProgram.unary_tail from OwfCommit.Model.SharedOpeningProgram

theorem boot_machine (M : Hardware) (n Q : ℕ)
    (bound : ∀ v, emitted M n (SharedOpeningProgram.Query.source n).encode = some v →
      v.length ≤ Q) :
    boot Q (emitted M n (SharedOpeningProgram.Query.source n).encode) =
      (machine M).source n := by
  let w := (SharedOpeningProgram.Query.source n).encode
  cases ran : M.gates.run n w with
  | none =>
    simp only [w] at ran
    simp [boot,emitted,ran,machine,sourcePhysical,sourceLoad]
    rfl
  | some out =>
    simp only [w] at ran
    have width := bound out.output (by rw [emitted,ran]; rfl)
    cases count : GraphWire.readUnary out.output with
    | none => simp [boot,emitted,ran,machine,sourcePhysical,sourceLoad,count]; rfl
    | some pair =>
      obtain ⟨p,tail⟩ := pair
      cases read : GateStream.decode tail with
      | none => simp [boot,emitted,ran,machine,sourcePhysical,sourceLoad,count,read]; rfl
      | some b =>
        have room := (GateStream.decode_size read).trans
          ((OwfCommit.SharedOpeningProgram.unary_tail count).trans width)
        by_cases fit : p ≤ b.qubits
        · have ok : sourceLoad M n =
              some ⟨p,OwfCommit.SharedOpeningProgram.fromBlock p b fit⟩ := by
            simp [sourceLoad,ran,count,read,fit]
          simp only [machine,sourcePhysical,ok,Option.getD_some]
          simp [boot,emitted,ran,count,read,fit,room,install_eq,prepared]
        · simp [boot,emitted,ran,machine,sourcePhysical,sourceLoad,count,read,fit]
          rfl

end
end OwfCommit.CircuitModel
