import OwfCommit.Circuits.MeasuredPrograms.Extend
import OwfCommit.Arguments.Implementation.Writer
import OwfCommit.Recording.ResponseSampler.Data

/-! Uniformity of persistent-wire insertion. The original gate addresses
already encode the distinction between data and measured wires. -/
namespace OwfCommit.MeasuredProgramExtend

open StackProgramCode StackProgramUnary StackProgramCompose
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
open VerifierInputLoad (instructions gatesOf)
open GateStreamCodeCommands (Byte one substitute)
open ArgumentImplementationWriter (route)
open ArgumentImplementationPad (original block)
open ResponseSamplerData (Serves)
open MeasuredProgramPlan (Plan)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

section Raw
variable (p n : ℕ) {e : ℕ}

def shift (a : ℕ) : ℕ := if a < p then a else a+n

def opcode : Raw → Raw
  | .h a => .h (shift p n a)
  | .t a => .t (shift p n a)
  | .x a => .x (shift p n a)
  | .cnot a b => .cnot (shift p n a) (shift p n b)
  | .toffoli a b c => .toffoli (shift p n a) (shift p n b) (shift p n c)

def command (s : RawStep) : RawStep := ⟨opcode p n s.gate,s.inverse⟩

theorem route_command (s : Step gates (2^(p+e))) :
    rawStep (renameStep (route p n e) s) = command p n (rawStep s) := by
  rw [CircuitWiringCommands.rawStep_rename]
  obtain ⟨⟨q,dim,g⟩,inv⟩ := s
  obtain rfl : q = p+e := Nat.pow_right_injective Nat.one_lt_two dim
  cases g <;> simp only [CircuitWiringCommands.command,CircuitWiringCommands.opcode,
    CircuitWiringCommands.address_val, ArgumentImplementationWriter.address, command,opcode,shift,
    rawStep, Local.raw]

theorem stream (s : List (Step gates (2^(p+e)))) :
    (rename (route p n e) s).map rawStep =
      (s.map rawStep).flatMap (fun i => [command p n i]) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change rawStep (renameStep _ a) :: (rename _ s).map rawStep = _
    rw [route_command,ih,List.map_cons,List.flatMap_cons]
    rfl

open private OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding

theorem word_code (W : SharedOpening.Word (2^p) (2^p)) :
    instructions (word n W) = (instructions W).flatMap (fun i => [command p n i]) := by
  rw [← ArgumentImplementationWriter.raw W, ← stream, ArgumentImplementationWriter.route_eq]
  exact VerifierInputLoad.cast_raw (pow_add 2 (p+n) W.env) (block W n).forward

theorem gates_code (M : Option (SharedOpening.Word (2^p) (2^p))) :
    gatesOf (M.map (word n)) = (gatesOf M).flatMap (fun i => [command p n i]) := by
  cases M with
  | none => rfl
  | some W => exact word_code p n W

end Raw

variable {X : Type} {r p n j k m t : X → ℕ} {u : X → Word}

theorem shifted (input : Fits r u) (P : Computes r u (digits p)) (N : Computes r u (digits n))
    {a : X → ℕ} (A : Computes r u (digits a)) :
    Computes r u (digits (fun x => shift (p x) (n x) (a x))) :=
  (WordAlgorithmSum.testLt input A P A (plus input A N)).output (fun _ => rfl)

theorem encoded (input : Fits r u) (P : Computes r u (digits p)) (N : Computes r u (digits n))
    {w : X → Word} (W : Computes r u w) :
    Byte r u (fun x => command (p x) (n x) (peek (w x))) := by
  have fields := drop input W (number input 4)
  have A := shifted input P N (prefixLen input fields)
  have B := shifted input P N (prefixLen input (suffix input fields))
  have C := shifted input P N (prefixLen input (suffix input (suffix input fields)))
  have F := first input (drop input W (number input 3))
  apply VerifierInputStep.dispatch input W
    (out := fun x g => encodeStep ⟨opcode (p x) (n x) g, (peek (w x)).inverse⟩)
  · exact GateStreamCodeCommands.h input F A
  · exact GateStreamCodeCommands.t input F A
  · exact GateStreamCodeCommands.x input F A
  · exact GateStreamCodeCommands.cnot input F A B
  · exact GateStreamCodeCommands.toffoli input F A B C

theorem add_commands (input : Fits r u) (P : Computes r u (digits p))
    (N : Computes r u (digits n))
    (W : ∀ x, Option (SharedOpening.Word (2^p x) (2^p x)))
    (V : Commands r u (fun x => gatesOf (W x))) :
    Commands r u (fun x => gatesOf ((W x).map (word (n x)))) := by
  have result : Commands r u (fun x =>
      (gatesOf (W x)).flatMap (fun i => [command (p x) (n x) i])) := by
    apply substitute input V (g := fun x i => [command (p x) (n x) i])
    intro Y a v s h U S
    apply one h
    apply (encoded h (U.seq (P.restrict a)) (U.seq (N.restrict a)) S).output
    intro y
    have eq := peek_ok (s y) []
    rw [List.append_nil] at eq
    simp only [eq]
  exact result.output fun x => congrArg (serial encodeStep) (gates_code _ _ (W x)).symm

theorem serves {α : X → Type} {P : ∀ x, Plan (α x) (2^p x) (m x)}
    {enc : ∀ x, α x → Word}
    (Pbits : Computes r u (digits p)) (J : Computes r u (digits j)) (K : Computes r u (digits k))
    (H : Serves r u P t enc) :
    Serves r u (fun x => extend (j x) (k x) (P x)) t enc where
  output a h G S ht := H.output a h G S ht
  command a h G S ht := by
    have v := H.command a h G S ht
    have A := G.get Pbits
    have B := G.get J
    have C := G.get K
    have two := number G.fit 2
    have AB := plus G.fit A B
    have W := add_commands G.fit A B (fun y => (P (a y)).word (h y)) v
    have Q := add_commands G.fit AB two
      (fun y => ((P (a y)).word (h y)).map (word (j (a y)))) W
    exact add_commands G.fit (plus G.fit AB two) (plus G.fit C two)
      (fun y => (((P (a y)).word (h y)).map (word (j (a y)))).map (word 2)) Q

end
end OwfCommit.MeasuredProgramExtend
