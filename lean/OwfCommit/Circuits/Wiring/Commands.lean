import OwfCommit.Circuits.Wiring.Basic
import OwfCommit.Machines.GateStreams.Commands

/-! Uniformly substitute the addresses in an encoded stream of physical gates. -/
namespace OwfCommit.CircuitWiringCommands

open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmLoop WordAlgorithmSlice WordAlgorithmTable
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmScan (prefixLen)
open WordAlgorithmSequence (serial)
open FiniteGateSet CircuitWiring
open GateStream (rawStep encodeStep)
open SimulatorCost (Step)
open VerifierInputField (peek first suffix peek_ok)
open VerifierInputList (Commands)
open GateStreamCodeCommands (Byte one substitute)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Raw

variable {k n : ℕ} (e : Fin k ↪ Fin n)

/-- The extension to raw data sends an invalid operand to the first invalid
physical address. The typed stream only uses the first branch. -/
def address (a : ℕ) : ℕ := if h : a < k then (e ⟨a,h⟩).val else n

@[simp] theorem address_val (i : Fin k) : address e i.val = (e i).val := by
  simp [address, i.isLt]

def opcode : Raw → Raw
  | .h a => .h (address e a)
  | .t a => .t (address e a)
  | .x a => .x (address e a)
  | .cnot a b => .cnot (address e a) (address e b)
  | .toffoli a b c => .toffoli (address e a) (address e b) (address e c)

def command (s : RawStep) : RawStep := ⟨opcode e s.gate,s.inverse⟩

theorem rawStep_rename (s : Step gates (2^k)) :
    rawStep (renameStep e s) = command e (rawStep s) := by
  obtain ⟨⟨q,dim,g⟩,inv⟩ := s
  obtain rfl : q = k := Nat.pow_right_injective Nat.one_lt_two dim
  change rawStep (stepOf (renameLocal e g) inv) = command e (rawStep (stepOf g inv))
  cases g <;> simp only [command,rawStep,stepOf,renameLocal,Local.raw,opcode,address_val]

theorem stream (w : List (Step gates (2^k))) :
    (rename e w).map rawStep = (w.map rawStep).flatMap (fun s => [command e s]) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change rawStep (renameStep e s) :: (rename e w).map rawStep = _
    rw [rawStep_rename,ih,List.map_cons,List.flatMap_cons]
    rfl

end Raw

variable {X Y : Type} {r k n : X → ℕ} {u : X → Word}
    (e : ∀ x, Fin (k x) ↪ Fin (n x))

/-- Each operand is looked up on the original input, paired with its unary index.
The guarded call also handles an empty domain of logical wires. -/
theorem lookup (K : Computes r u (digits k)) (N : Computes r u (digits n))
    (E : Given r u k (fun x i => ones (e x i).val))
    (p : Y → X) {v : Y → Word} (input : Fits (fun y => r (p y)) v)
    (U : Computes (fun y => r (p y)) v (fun y => u (p y)))
    {a : Y → ℕ} (A : Computes (fun y => r (p y)) v (digits a)) :
    Computes (fun y => r (p y)) v (digits fun y => address (e (p y)) (a y)) := by
  apply branch input (natLt input A (U.seq (K.restrict p)))
  · let I := {y : Y // a y < k (p y)}
    let f := fun y : I => y.val
    let j : I → Range k := fun y => ⟨p y.val,⟨a y.val,y.property⟩⟩
    have pair := WordAlgorithmPair.mk (Poly.restrict input f) (A.restrict f) (U.restrict f)
    apply (pair.seq (Computes.restrict E j)).output
    intro y
    simp only [digits,address,dite_eq_left y.property,j]
  · let f := fun y : {y : Y // ¬ a y < k (p y)} => y.val
    apply ((U.seq (N.restrict p)).restrict f).output
    intro y
    simp only [digits,address,dite_eq_right y.property,f]

theorem encoded (K : Computes r u (digits k)) (N : Computes r u (digits n))
    (E : Given r u k (fun x i => ones (e x i).val))
    (p : Y → X) {v w : Y → Word} (input : Fits (fun y => r (p y)) v)
    (U : Computes (fun y => r (p y)) v (fun y => u (p y)))
    (W : Computes (fun y => r (p y)) v w) :
    Byte (fun y => r (p y)) v (fun y => command (e (p y)) (peek (w y))) := by
  have fields := drop input W (number input 4)
  have A := lookup e K N E p input U (prefixLen input fields)
  have B := lookup e K N E p input U (prefixLen input (suffix input fields))
  have C := lookup e K N E p input U (prefixLen input (suffix input (suffix input fields)))
  have F := first input (drop input W (number input 3))
  apply VerifierInputStep.dispatch input W
    (out := fun y g => encodeStep ⟨opcode (e (p y)) g, (peek (w y)).inverse⟩)
  · exact GateStreamCodeCommands.h input F A
  · exact GateStreamCodeCommands.t input F A
  · exact GateStreamCodeCommands.x input F A
  · exact GateStreamCodeCommands.cnot input F A B
  · exact GateStreamCodeCommands.toffoli input F A B C

/-- Renaming is uniformly generable from the original word and an indexed
routine for the injection. The two widths may vary with every input. -/
theorem commands (w : ∀ x, List (Step gates (2^(k x)))) (input : Fits r u)
    (K : Computes r u (digits k)) (N : Computes r u (digits n))
    (E : Given r u k (fun x i => ones (e x i).val))
    (W : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => (rename (e x) (w x)).map rawStep) := by
  have result : Commands r u (fun x =>
      ((w x).map rawStep).flatMap (fun s => [command (e x) s])) := by
    apply substitute input W (g := fun x s => [command (e x) s])
    intro Y p v s h U S
    apply one h
    apply (encoded e K N E p h U S).output
    intro y
    have eq := peek_ok (s y) []
    rw [List.append_nil] at eq
    simp only [eq]
  exact result.output fun x => congrArg (serial encodeStep) (stream (e x) (w x)).symm

end OwfCommit.CircuitWiringCommands
