import OwfCommit.Arguments.Implementation.Writer
import OwfCommit.Arguments.Implementation.Prepare
import OwfCommit.Simulation.Coherent.Stage

/-! Move environmental operands past additional private wires. Only the
original raw instructions and the two private widths are required, even
when the source controller has no separate environment-size output. -/
namespace OwfCommit.TerminalCircuitShift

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
open VerifierInputWalk (Steps)
open ArgumentImplementationWriter (route route_eq raw)
open VerifierInputLoad (instructions gatesOf cast_raw)
open ArgumentImplementationPad (widen original block)
open ArgumentImplementationPrepare (direct)
open WordAlgorithmSum (testLt)
set_option quotPrecheck false
set_option maxHeartbeats 830000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open private OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding

section Plain
variable (p k : ℕ)

def addr (a : ℕ) := if a < p then a else a+k

def opcode : Raw → Raw
  | .h a => .h (addr p k a)
  | .t a => .t (addr p k a)
  | .x a => .x (addr p k a)
  | .cnot a b => .cnot (addr p k a) (addr p k b)
  | .toffoli a b c => .toffoli (addr p k a) (addr p k b) (addr p k c)

def command (s : RawStep) : RawStep := ⟨opcode p k s.gate,s.inverse⟩

theorem code {e : ℕ} (s : Step gates (2^(p+e))) :
    rawStep (renameStep (route p k e) s) = command p k (rawStep s) := by
  obtain ⟨⟨q,dim,g⟩,inv⟩ := s
  obtain rfl : q = p+e := Nat.pow_right_injective Nat.one_lt_two dim
  rw [CircuitWiringCommands.rawStep_rename]
  cases g <;> simp only [CircuitWiringCommands.command,CircuitWiringCommands.opcode,
    command,opcode,rawStep,Local.raw,CircuitWiringCommands.address_val,
    ArgumentImplementationWriter.address,addr]

theorem stream {e : ℕ} (w : Steps (p+e)) :
    (rename (route p k e) w).map rawStep = (w.map rawStep).flatMap (fun s => [command p k s]) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change rawStep (renameStep _ s) :: (rename _ w).map rawStep = _
    rw [code,ih,List.map_cons,List.flatMap_cons]
    rfl

theorem shift (W : SharedOpening.Word (2^p) (2^p)) :
    instructions (widen W k) = (instructions W).flatMap (fun s => [command p k s]) := by
  rw [← raw W,← stream p k (original W),route_eq]
  unfold instructions widen
  simp only [OwfCommit.OpeningCommonLayoutPadding.castWord,cast_raw]
  rfl

theorem count (W : SharedOpening.Word (2^p) (2^p)) :
    (widen W k).gates.length = W.gates.length := by
  have eq := congrArg List.length (shift p k W)
  rw [← List.map_eq_flatMap] at eq
  simpa only [instructions,List.length_map] using eq

theorem direct_code (w : Steps p) : instructions (direct w).word = w.map rawStep :=
  cast_raw (pow_add 2 p 0) w

end Plain

variable {X : Type} {r p k : X → ℕ} {u v : X → Word}

theorem encoded (input : Fits r u) (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (W : Computes r u v) : Byte r u (fun x => command (p x) (k x) (peek (v x))) := by
  have fields := drop input W (number input 4)
  have op {a : X → ℕ} (A : Computes r u (digits a)) :
      Computes r u (digits fun x => addr (p x) (k x) (a x)) :=
    testLt input A P A (plus input A K)
  have A := op (prefixLen input fields)
  have B := op (prefixLen input (suffix input fields))
  have C := op (prefixLen input (suffix input (suffix input fields)))
  have F := first input (drop input W (number input 3))
  apply VerifierInputStep.dispatch input W
    (out := fun x g => encodeStep ⟨opcode (p x) (k x) g, (peek (v x)).inverse⟩)
  · exact GateStreamCodeCommands.h input F A
  · exact GateStreamCodeCommands.t input F A
  · exact GateStreamCodeCommands.x input F A
  · exact GateStreamCodeCommands.cnot input F A B
  · exact GateStreamCodeCommands.toffoli input F A B C

theorem commands (w : ∀ x, Option (SharedOpening.Word (2^p x) (2^p x))) (input : Fits r u)
    (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (W : Commands r u (fun x => gatesOf (w x))) :
    Commands r u (fun x => gatesOf ((w x).map fun a => widen a (k x))) := by
  have result : Commands r u (fun x =>
      (gatesOf (w x)).flatMap (fun s => [command (p x) (k x) s])) := by
    apply substitute input W (g := fun x s => [command (p x) (k x) s])
    intro Y f z s h U S
    apply one h
    apply (encoded h (U.seq (P.restrict f)) (U.seq (K.restrict f)) S).output
    intro y
    have eq := peek_ok (s y) []
    rw [List.append_nil] at eq
    simp only [eq]
  apply result.output
  intro x
  dsimp only
  cases w x with
  | none => rfl
  | some a => exact congrArg (serial encodeStep) (shift (p x) (k x) a).symm

end
end OwfCommit.TerminalCircuitShift
