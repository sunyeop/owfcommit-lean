import OwfCommit.Circuits.Inverters.FlagRead

/-! # Moving the success bit together with the n-bit candidate -/
namespace OwfCommit.FlaggedInverter.Flagged

open CanonicalCircuit (Family Layout)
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

variable {d : ℕ → ℕ} (A : Flagged d)

def put (n : ℕ) :
    Layout (A.body.width n) (FrontierCircuit.width n (d n) 0 (n+1) (A.body.width n))
      (d n) (n+1) where
  k := n+1+(n+(d n+1)+0)
  src := n+1+n+1
  dst := 0
  input := 0
  output := 0
  inside := by unfold FrontierCircuit.width; omega
  srcFit := by omega
  dstFit := by omega
  inputFit := by simpa using A.body.receives n
  outputFit := by simpa using A.room n

def toFrontier (h : Width d) : FrontierCircuit.Family d where
  data n := n+1
  reserve _ := 0
  ancilla := A.body.width
  commands n := ((A.put n).circuit (A.body.steps n)).map rawStep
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
    have P := plus F R (plus F E A.body.fields.1)
    have U := Layout.uniform A.put (w := A.body.steps) F P A.body.fields.1 D R K
      (plus F (plus F R N) Y) Z Z Z A.body.fields.2
    exact (unary_iff _).mpr (CircuitTMReverse.Uniform.of_computes
      (WordAlgorithmPair.mk F D (WordAlgorithmPair.mk F Z (WordAlgorithmPair.mk F R
        (WordAlgorithmPair.mk F A.body.fields.1 U)))))

theorem toFrontier_eq (h : Width d) (n : ℕ) :
    (A.toFrontier h).circuit n =
      FrontierCircuit.interpret ((A.put n).circuit (A.body.steps n)) :=
  parse_emit _

theorem toFrontier_bits (h : Width d) (n : ℕ) (y : Bits (d n)) :
    reservedBits (A.toFrontier h) n y = A.bits n y := by
  rw [reservedBits,toFrontier_eq,bits,A.body.circuit_eq]
  exact (A.put n).exact_output (A.body.steps n) y

theorem toFrontier_run (h : Width d) :
    (A.toFrontier h).toStandard.run = A.run := by
  rw [← reserved_eq]
  funext n y
  rw [reserved,A.toFrontier_bits]
  rfl

theorem toFrontier_size (h : Width d) (n : ℕ) :
    ((A.toFrontier h).circuit n).length = 3*d n + (A.body.circuit n).length + 3*(n+1) := by
  rw [toFrontier_eq,A.body.circuit_eq,FrontierCircuit.interpret_length,
    FrontierCircuit.interpret_length,Layout.size]

end
end OwfCommit.FlaggedInverter.Flagged
