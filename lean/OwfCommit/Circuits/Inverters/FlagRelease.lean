import OwfCommit.Circuits.Inverters.FlagRead

/-! # The ordinary output port after a normalized measured computation -/
namespace OwfCommit.FlaggedInverter.Flagged

open CanonicalCircuit (Family Layout)
open FrontierCircuit (legal parse_emit)
open CircuitInverter (sized_iff)
open UniformTuringMachine (unary_iff)
open CircuitBasis (publicFits ports_sized)
open WordAlgorithmCalc (identity)
open WordAlgorithmJoin (digits plus number)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {d : ℕ → ℕ} (B : FrontierCircuit.Family d)

def get (n : ℕ) : Layout (B.wires n) (d n+(n+1)+B.wires n) (d n) (n+1) where
  k := d n+(n+1)
  src := 0
  dst := 0
  input := B.data n+n+1
  output := 0
  inside := le_rfl
  srcFit := by omega
  dstFit := by omega
  inputFit := by unfold FrontierCircuit.Family.wires FrontierCircuit.width; omega
  outputFit := inside B n

def plain : Family d where
  width n := d n+(n+1)+B.wires n
  commands n := ((get B n).circuit (B.toStandard.word n)).map rawStep
  valid _ := legal _
  receives _ := by omega
  returns _ := by omega
  uniform := by
    obtain ⟨D,C,Q,A,W⟩ := Family.reserved_fields B
    have F := publicFits
    have N := identity (id : ℕ → ℕ) (digits id)
    have Y := number F 1
    have Z := number F 0
    have D' := (sized_iff _).mp D
    have Q' := (sized_iff _).mp Q
    have R := (sized_iff _).mp (Q.add ((ports_sized D C).add A))
    have O := plus F N Y
    have K := plus F D' O
    have P := plus F K R
    have U := Layout.uniform (get B) (w := B.toStandard.word) F P R D' O K Z Z
      (plus F (plus F Q' N) Y) Z W
    exact (unary_iff _).mpr (CircuitTMReverse.Uniform.of_computes (WordAlgorithmPair.mk F P U))

def ofFrontier : Flagged d := ⟨plain B,fun n => by change n+1 ≤ d n+(n+1)+B.wires n; omega⟩

theorem plain_eq (n : ℕ) :
    (plain B).circuit n =
      FrontierCircuit.interpret ((get B n).circuit (B.toStandard.word n)) :=
  parse_emit _

theorem ofFrontier_bits (n : ℕ) (y : Bits (d n)) :
    (ofFrontier B).bits n y = reservedBits B n y := by
  simp only [bits,ofFrontier,plain_eq,reservedBits,B.circuit_eq]
  exact (get B n).exact_output (B.toStandard.word n) y

theorem ofFrontier_run : (ofFrontier B).run = reserved B := by
  funext n y
  rw [run,ofFrontier_bits]
  rfl

theorem ofFrontier_size (n : ℕ) :
    ((ofFrontier B).body.circuit n).length = 3*d n + (B.circuit n).length + 3*(n+1) := by
  simp only [ofFrontier,plain_eq,B.circuit_eq,FrontierCircuit.interpret_length,Layout.size]

end
end OwfCommit.FlaggedInverter.Flagged
