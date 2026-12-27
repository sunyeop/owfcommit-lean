import OwfCommit.Circuits.Uniform.CanonicalFamily
import OwfCommit.Circuits.Uniform.CanonicalMove

/-!
# From ordinary ports to the reserved ports of the reduction

The only extra public computation needed in this direction is the input
length d(n). An exact polynomial-time evaluator supplies this computation.
The register exchange works even if the two exposed fields overlap.
-/
namespace OwfCommit.CanonicalCircuit.Family

open FrontierCircuit (legal parse_emit)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open UniformTuringMachine (unary_iff)
open CircuitBasis (publicFits)
open WordAlgorithmCalc (identity)
open WordAlgorithmJoin (digits plus number)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 830000

variable {d : ℕ → ℕ} (A : Family d)

def reserved (n : ℕ) :
    Layout (A.width n) (FrontierCircuit.width n (d n) 0 (n+1) (A.width n)) (d n) n where
  k := n+1+(n+(d n+1)+0)
  src := n+1+n+1
  dst := 1
  input := 0
  output := 0
  inside := by unfold FrontierCircuit.width; omega
  srcFit := by omega
  dstFit := by omega
  inputFit := by simpa using A.receives n
  outputFit := by simpa using A.returns n

def toFrontier (h : Width d) : FrontierCircuit.Family d where
  data n := n+1
  reserve _ := 0
  ancilla := A.width
  commands n := ((A.reserved n).circuit (A.steps n)).map rawStep
  range _ := le_rfl
  legal _ := legal _
  uniform := by
    have F := publicFits
    have N := identity (id : ℕ → ℕ) (digits id)
    have D := (sized_iff _).mp ((width_iff _).mp h)
    have Y := number F 1
    have Z := number F 0
    have R := plus F N Y
    have E := plus F (plus F N (plus F D Y)) Z
    have K := plus F R E
    have P := plus F R (plus F E A.fields.1)
    have U := Layout.uniform A.reserved (w := A.steps) F P A.fields.1 D N K
      (plus F (plus F R N) Y) Y Z Z A.fields.2
    exact (unary_iff _).mpr (CircuitTMReverse.Uniform.of_computes
      (WordAlgorithmPair.mk F D (WordAlgorithmPair.mk F Z (WordAlgorithmPair.mk F R (WordAlgorithmPair.mk F A.fields.1 U)))))

theorem toFrontier_eq (h : Width d) (n : ℕ) :
    (A.toFrontier h).circuit n =
      FrontierCircuit.interpret ((A.reserved n).circuit (A.steps n)) :=
  parse_emit _

theorem toFrontier_answers (h : Width d) : (A.toFrontier h).answers = A.answers := by
  funext n y
  rw [FrontierCircuit.Family.answers,toFrontier_eq,answers,circuit_eq,answer_eq]
  exact (A.reserved n).exact_output (A.steps n) y

theorem toFrontier_size (h : Width d) (n : ℕ) :
    ((A.toFrontier h).circuit n).length = 3*d n + (A.circuit n).length + 3*n := by
  rw [toFrontier_eq,circuit_eq,FrontierCircuit.interpret_length,
    FrontierCircuit.interpret_length,Layout.size]

end
end OwfCommit.CanonicalCircuit.Family
