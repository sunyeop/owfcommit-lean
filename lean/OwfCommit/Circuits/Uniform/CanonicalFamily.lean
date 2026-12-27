import OwfCommit.Circuits.Frontier.Basic
import OwfCommit.Circuits.Uniform.CanonicalLaw

/-!
# Unary uniform circuits with overlapping input and output registers

On unary `n` a polynomial-time printer writes one width and a list of
addressed gates. The image starts at wire zero and the remaining wires start
at zero. The first `n` bits of the final computational-basis measurement form
the answer. Every circuit returns a candidate, with no flag, random tape or
size header on the input wires.
-/
namespace OwfCommit.CanonicalCircuit

open Cslib.Quantum (Circuit inputState)
open FrontierCircuit (Legal program alphabet interpret program_eq isOver encode_parse)
open FiniteGateSet (RawStep decodeStep)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open WordAlgorithmPair (pack pair head tail)
open UniformTuringMachine (Polynomial unary_iff)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmFlush (fits_of_computes)
open CircuitBasis (publicFits)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

def describe (p : ℕ) (g : List RawStep) : Message :=
  pack p (serial encodeStep g)

/--
A unary-uniform inverter for images of length `d n`. Every command is
legal at the printed width, which must fit the input and output
separately.
-/
structure Family (d : ℕ → ℕ) where
  width : ℕ → ℕ
  commands : ℕ → List RawStep
  valid : ∀ n, Legal (width n) (commands n)
  receives : ∀ n, d n ≤ width n
  returns : ∀ n, n ≤ width n
  uniform : Polynomial id (fun n => List.replicate n true)
    (fun n => describe (width n) (commands n))

variable {d : ℕ → ℕ}

namespace Family

variable (A : Family d)

def circuit (n : ℕ) : Circuit (A.width n) := program (A.width n) (A.commands n)

def answer (n : ℕ) (x : Bits (A.width n)) : Bits n := fun i => x (Fin.castLE (A.returns n) i)

/-- Measure the final register on image `y` and retain the first `n` bits. -/
def answers (n : ℕ) (y : Bits (d n)) : PMF (Bits n) :=
  (Circuit.measure (A.circuit n) (inputState (A.width n) (List.ofFn y))).map (A.answer n)

/--
Choose `x` uniformly, run the inverter on `f n x` and accept any `z` with
the same image. A collision is a successful inversion.
-/
def success (f : FunctionFamily d) (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (A.answers n (f n x)).map (fun z => decide (f n z = f n x))) true

def steps (n : ℕ) : Steps (A.width n) := (A.commands n).filterMap (decodeStep (A.width n))

theorem encode (n) : (A.steps n).map rawStep = A.commands n := encode_parse _ (A.valid n)

theorem circuit_eq (n) : A.circuit n = interpret (A.steps n) := program_eq _ _

theorem fixed (n) : Circuit.IsOver alphabet (A.circuit n) := by
  rw [circuit_eq]
  exact isOver _

theorem length (n) : (A.circuit n).length = (A.commands n).length := by
  rw [circuit_eq,FrontierCircuit.interpret_length]
  exact (List.length_map (f := rawStep) (as := A.steps n)).symm.trans
    (congrArg List.length (A.encode n))

theorem fields :
    Computes id (digits id) (digits A.width) ∧
      Commands id (digits id) (fun n => (A.steps n).map rawStep) := by
  let c := fun n => serial encodeStep (A.commands n)
  have h : Computes id (digits id) (pair A.width c) := ((unary_iff _).mp A.uniform).computes
  have F := fits_of_computes h publicFits
  simp only [encode]
  exact ⟨h.seq (head F),h.seq (tail F)⟩

/--
The printer's time bound controls both the number of wires and the number
of gates in the parsed circuit.
-/
theorem polynomial : Poly id (fun n => A.width n + (A.circuit n).length) := by
  obtain ⟨M,h⟩ := ((unary_iff _).mp A.uniform).stack
  refine ((self id).add ((self id).fuel M)).mono (fun n => ?_)
  obtain ⟨r,h,out⟩ := h n
  have le := (M.run_bounds h).1.trans (M.run_bounds h).2
  rw [out] at le
  simp only [describe,serial,WordAlgorithmPair.pack_len] at le
  rw [length]
  simp only [id_eq]
  omega

theorem answer_eq (n) :
    A.answer n = field 0 (show 0+n ≤ A.width n by simpa using A.returns n) := by
  funext x j
  apply congrArg x
  exact Fin.ext (by simp)

end Family

/-- Every uniform inverter family has negligible average success. -/
def Hard (f : FunctionFamily d) : Prop :=
  ∀ A : Family d, Negligible (A.success f)

/--
One deterministic polynomial-time machine maps each input word to the
exact output of the function at that length.
-/
def Evaluated (f : FunctionFamily d) : Prop :=
  ∃ F, Polynomial List.length id F ∧ ∀ n x, F (List.ofFn x) = List.ofFn (f n x)

/--
Exact classical evaluation and average-case inversion hardness for the
same function family.
-/
def OWF (f : FunctionFamily d) : Prop := Evaluated f ∧ Hard f

/-- Exact evaluation suffices to generate the image length in unary. -/
theorem Evaluated.width {f : FunctionFamily d} (h : Evaluated f) :
    CircuitStandard.Width d :=
  ((FrontierCircuit.evaluated_iff f).mp h).width

end
end OwfCommit.CanonicalCircuit
