import OwfCommit.Circuits.Adaptive.Inverter
import OwfCommit.Circuits.Participants.SelectorDirect

/-!
# Public wiring for a fixed quantum inverter

Each quantum switch has a copy of a common NAND layout. Fixed bits at
the front and back of a copy's input specify the time and gate address.
Between them the input wires carry the image followed by the fair tape.
The view below does not call a finite controller at run time.
-/

namespace OwfCommit.CircuitInverterBudget

open CircuitInverter (Input Inverter query)
open CircuitGates (Circuit wiring emit)
open CircuitBoolean (Layout Clock)
open CircuitSimulatorMask (request request_length)
open CircuitSimulatorDriver (Decoder)
open UniformInverter (Readout)
open FiniteGateSet (Local RawStep)
open GateStream (rawStep encodeStep unary)
open WordAlgorithmPair (pack)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmGather (gather)
open StackProgramUnary (ones)
open private OwfCommit.CircuitSelector.padded from OwfCommit.Circuits.Participants.SelectorDirect

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2000

/-- The port accepts the same number of bits for every address, even for
the shortest opcode and earliest sweep. -/
def capacity (n m c q t : ℕ) := t + 2*(n+(m+c+1)) + 3*q + 6

def front (n m c k : ℕ) : Message := unary k ++ unary (n+(m+c+1)) ++ unary n

def back (n m c q t k : ℕ) (a : RawStep) : Message :=
  let l := (front n m c k).length + (m+c) + (encodeStep a).length
  encodeStep a ++ true :: List.replicate (capacity n m c q t-l) false

variable {n m c q t : ℕ}

def payload (n : ℕ) (y : Bits m) (z : Bits c) : Input :=
  ⟨n,List.ofFn y ++ List.ofFn z⟩

def port (n : ℕ) (y : Bits m) (z : Bits c) (k : Fin t) (g : Local q) (b : Bool) :=
  front n m c k.val ++ (List.ofFn y ++ List.ofFn z) ++ back n m c q t k.val ⟨g.raw,b⟩

theorem port_eq (n : ℕ) (y : Bits m) (z : Bits c) (k : Fin t) (g : Local q) (b : Bool) :
    port n y z k g b = Clock.pad (capacity n m c q t)
      (request (query (payload n y z)) k.val g b) := by
  let w := query (payload n y z)
  have len : w.length = n+(m+c+1) := by
    simp only [w,query,payload,WordAlgorithmPair.pack_len,List.length_append,List.length_ofFn]
  have bound : (request w k.val g b).length ≤ capacity n m c q t :=
    (request_length w k.val g b).trans (by rw [len]; unfold capacity; omega)
  have eq : request w k.val g b =
      front n m c k.val ++ (List.ofFn y ++ List.ofFn z) ++ encodeStep ⟨g.raw,b⟩ := by
    rw [request,joinWords,len]
    simp [front,w,payload,query,pack,unary,ones,List.append_assoc]
  rw [Clock.pad_eq,List.take_of_length_le bound,eq]
  simp only [port,back,List.length_append,List.length_ofFn,List.append_assoc,Nat.add_assoc]

theorem port_length (n : ℕ) (y : Bits m) (z : Bits c) (k : Fin t) (g : Local q) (b : Bool) :
    (port n y z k g b).length = capacity n m c q t + 1 := by
  rw [port_eq,Clock.pad_length]

theorem port_decode (n : ℕ) (y : Bits m) (z : Bits c) (k : Fin t) (g : Local q) (b : Bool) :
    CircuitNP.decode (port n y z k g b) = request (query (payload n y z)) k.val g b := by
  rw [port_eq,Clock.decode_pad,List.take_of_length_le]
  apply (request_length _ _ _ _).trans
  simp only [query,payload,WordAlgorithmPair.pack_len,List.length_append,List.length_ofFn,capacity]
  omega

structure Board (n m : ℕ) where
  coins : ℕ
  qubits : ℕ
  sweeps : ℕ
  read : Readout
  nand : Layout (capacity n m coins qubits sweeps+1)

namespace Board

variable (B : Board n m)

def circuit (y : Bits m) (z : Bits B.coins) : Circuit B.qubits :=
  ⟨B.sweeps,fun i g b => (CircuitNP.decode (B.nand.run (port n y z i g b))).headD false⟩

def execute (y : Bits m) (z : Bits B.coins) : PMF (Option (Bits n)) :=
  (CircuitBorn.born (B.circuit y z)).map (B.read.read n B.qubits)

def run (y : Bits m) : PMF (Option (Bits n)) :=
  (PMF.uniformOfFintype (Bits B.coins)).bind (B.execute y)

end Board

/-- The register widths and the readout are fixed for the entire family.
Only the length of the image affects the controller's input port. -/
def board (A : Inverter) (D : Decoder) (n m : ℕ) : Board n m :=
  ⟨A.coins n,A.qubits n,A.sweeps n,A.layout,
    D.layout (capacity n m (A.coins n) (A.qubits n) (A.sweeps n)+1)⟩

def Correct (A : Inverter) (D : Decoder) : Prop :=
  ∀ n m (y : Bits m) (z : Bits (A.coins n)) (k : Fin (A.sweeps n))
    (g : Local (A.qubits n)) (b : Bool),
    CircuitNP.decode ((board A D n m).nand.run (port n y z k g b)) =
      [(A.circuit (payload n y z)).enabled (k.cast (A.fixed _).symm) g b]

private theorem run_layout (D : Decoder) {w : Message} {r : ℕ} (len : w.length = r) :
    CircuitNP.decode ((D.layout r).run w) = D.run w := by
  subst r
  rfl

theorem correct (A : Inverter) : ∃ D : Decoder, Correct A D := by
  obtain ⟨f,F,acts⟩ := A.access
  obtain ⟨D,same⟩ := Decoder.of_uniform (OwfCommit.CircuitSelector.padded F)
  refine ⟨D,?_⟩
  intro n m y z k g b
  refine (run_layout D (port_length n y z k g b)).trans ?_
  rw [same]
  change f (CircuitNP.decode (port n y z k g b)) = _
  rw [port_decode]
  exact acts (payload n y z) (k.cast (A.fixed _).symm) g b

private theorem circuit_ext {C : Circuit q} {mask : Fin t → Local q → Bool → Bool}
    (h : C.depth = t) (eq : ∀ i g b, mask i g b = C.enabled (i.cast h.symm) g b) :
    (⟨t,mask⟩ : Circuit q) = C := by
  subst t
  exact congrArg (fun f => (⟨C.depth,f⟩ : Circuit q))
    (funext fun i => funext fun g => funext fun b => eq i g b)

namespace Correct

variable {A : Inverter} {D : Decoder} (H : Correct A D)
include H

theorem circuit (y : Bits m) (z : Bits (A.coins n)) :
    (board A D n m).circuit y z = A.circuit (payload n y z) := by
  refine circuit_ext (mask := ((board A D n m).circuit y z).enabled)
    (A.fixed (payload n y z)) ?_
  intro i g b
  exact congrArg (fun v => v.headD false) (H n m y z i g b)

theorem execute (y : Bits m) (z : Bits (A.coins n)) :
    (board A D n m).execute y z = A.execute (payload n y z) := by
  rw [Board.execute,H.circuit]
  rfl

theorem law (d : ℕ → ℕ) (n : ℕ) (y : Bits (d n)) :
    (board A D n (d n)).run y = A.run d n y := by
  unfold Board.run Inverter.run
  exact congrArg (PMF.bind (PMF.uniformOfFintype (Bits (A.coins n)))) (funext (H.execute y))

end Correct

end
end OwfCommit.CircuitInverterBudget
