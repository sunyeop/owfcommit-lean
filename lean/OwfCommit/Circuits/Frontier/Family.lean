import OwfCommit.Circuits.Frontier.Parser
import OwfCommit.Circuits.Frontier.Alphabet
import OwfCommit.Circuits.Uniform.StandardTotal
import OwfCommit.Circuits.Turing.MathlibTMEquivalence

/-!
# A uniform family evaluated by the CSLib Frontier circuit API

The Turing writer operates on unary n alone. Each address is checked
by the Frontier parser, including the local T and adjoint extension.
The initial bit string has the image y in the input field and is zero
everywhere else. Measurement always produces a full n-bit candidate.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (Circuit inputState)
open FiniteGateSet (RawStep decodeStep)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open WordAlgorithmPair (pack)
open CircuitTMReverse (Uniform)
open UniformTuringMachine (unary_iff)
open CircuitStandard (Width)
open CircuitBasis (ports)
open WordAlgorithmGrowth (Poly)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

def width (n d c q a : ℕ) := q + ((n + (d+1) + c) + a)

def describe (d c q a : ℕ) (l : List RawStep) :=
  pack d (pack c (pack q (pack a (serial encodeStep l))))

structure Family (d : ℕ → ℕ) where
  data : ℕ → ℕ
  reserve : ℕ → ℕ
  ancilla : ℕ → ℕ
  commands : ℕ → List RawStep
  range : ∀ n, n+1 ≤ data n
  legal : ∀ n, Legal (width n (d n) (reserve n) (data n) (ancilla n)) (commands n)
  uniform : UniformTuringMachine.Polynomial id (fun n => List.replicate n true)
    (fun n => describe (d n) (reserve n) (data n) (ancilla n) (commands n))

variable {d : ℕ → ℕ}

namespace Family

variable (A : Family d)

abbrev wires (n : ℕ) := width n (d n) (A.reserve n) (A.data n) (A.ancilla n)
def circuit (n : ℕ) : Circuit (A.wires n) := program (A.wires n) (A.commands n)

def initial (n : ℕ) (y : Bits (d n)) : Bits (A.wires n) :=
  inputState (A.wires n) (List.replicate (A.data n+n+1) false ++ List.ofFn y)

def output (n : ℕ) (x : Bits (A.wires n)) : Bits n := fun i =>
  x ⟨1+i.val,by have := A.range n; unfold wires width; omega⟩

def answers (n : ℕ) (y : Bits (d n)) : PMF (Bits n) :=
  (Circuit.measure (A.circuit n) (A.initial n y)).map (A.output n)

def success (f : FunctionFamily d) (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (A.answers n (f n x)).map (fun z => decide (f n z = f n x))) true

def toStandard : CircuitStandard.Circuit d where
  data := A.data
  reserve := A.reserve
  ancilla := A.ancilla
  readout := ⟨0,1⟩
  word n := (A.commands n).filterMap (decodeStep (A.wires n))
  uniform := by
    have e (n : ℕ) : ((A.commands n).filterMap (decodeStep (A.wires n))).map rawStep =
        A.commands n := encode_parse _ (A.legal n)
    change Uniform (fun n => describe (d n) (A.reserve n) (A.data n) (A.ancilla n)
      (((A.commands n).filterMap (decodeStep (A.wires n))).map rawStep))
    simp only [e]
    exact (unary_iff _).mp A.uniform

theorem circuit_eq (n : ℕ) : A.circuit n = interpret (A.toStandard.word n) :=
  program_eq _ _

theorem isOver (n : ℕ) : Circuit.IsOver alphabet (A.circuit n) := by
  rw [circuit_eq]
  exact FrontierCircuit.isOver _

theorem length (n : ℕ) : (A.circuit n).length = (A.commands n).length := by
  rw [circuit_eq,interpret_length]
  exact (List.length_map (f := rawStep) (as := A.toStandard.word n)).symm.trans
    (congrArg List.length (encode_parse _ (A.legal n)))

theorem polynomial : Poly id (fun n => A.wires n + (A.circuit n).length) := by
  simp only [circuit_eq,interpret_length]
  exact A.toStandard.polynomial

include A in
theorem generated_width : Width d := A.toStandard.width

def ofStandard (B : CircuitStandard.Circuit d) (fit : ∀ n, n+1 ≤ B.data n) : Family d where
  data := B.data
  reserve := B.reserve
  ancilla := B.ancilla
  commands n := (B.word n).map rawStep
  range := fit
  legal n := FrontierCircuit.legal (B.word n)
  uniform := (unary_iff _).mpr B.uniform

theorem roundtrip (B : CircuitStandard.Circuit d) (fit : ∀ n, n+1 ≤ B.data n)
    (n : ℕ) : (ofStandard B fit).toStandard.word n = B.word n := emitted (B.word n)

end Family

def Hard (f : FunctionFamily d) : Prop :=
  ∀ A : Family d, Negligible (A.success f)

def Evaluated (f : FunctionFamily d) : Prop :=
  ∃ F, UniformTuringMachine.Polynomial List.length id F ∧
    ∀ n x, F (List.ofFn x) = List.ofFn (f n x)

theorem evaluated_iff (f : FunctionFamily d) :
    Evaluated f ↔ CircuitStandard.Evaluated f :=
  exists_congr fun F => and_congr_left fun _ => UniformTuringMachine.direct_iff F

def OWF (f : FunctionFamily d) : Prop := Evaluated f ∧ Hard f

end
end OwfCommit.FrontierCircuit
