import OwfCommit.Circuits.Uniform.CanonicalReserve

/-!
# From a family with reserved fields to ordinary ports

A single unary generator extracts all fields of the original description,
inserts the two exchanges and emits only the total width and gate list.
-/
namespace OwfCommit.CanonicalCircuit.Family

open FrontierCircuit (legal parse_emit)
open CircuitInverter (Sized sized_iff)
open UniformTuringMachine (unary_iff)
open CircuitBasis (publicFits ports_sized)
open WordAlgorithmCalc (identity)
open WordAlgorithmJoin (digits plus number)
open GateStream (rawStep)
open VerifierInputList (Commands)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

variable {d : ℕ → ℕ} (B : FrontierCircuit.Family d)

def ordinary (n : ℕ) : Layout (B.wires n) (d n+n+B.wires n) (d n) n where
  k := d n+n
  src := 0
  dst := 0
  input := B.data n+n+1
  output := 1
  inside := le_rfl
  srcFit := by omega
  dstFit := by omega
  inputFit := by unfold FrontierCircuit.Family.wires FrontierCircuit.width; omega
  outputFit := by have := B.range n; unfold FrontierCircuit.Family.wires FrontierCircuit.width; omega

theorem reserved_fields :
    Sized d ∧ Sized B.reserve ∧ Sized B.data ∧ Sized B.ancilla ∧
      Commands id (digits id) (fun n => (B.toStandard.word n).map rawStep) := by
  obtain ⟨M,h⟩ := B.toStandard.uniform.stack
  let G : CircuitBasis.Family d :=
    ⟨B.reserve,B.data,B.ancilla,B.toStandard.readout,B.toStandard.word,M,h⟩
  exact G.fields

def ofFrontier : Family d where
  width n := d n+n+B.wires n
  commands n := ((ordinary B n).circuit (B.toStandard.word n)).map rawStep
  valid _ := legal _
  receives _ := by omega
  returns _ := by omega
  uniform := by
    obtain ⟨D,C,Q,A,W⟩ := reserved_fields B
    have F := publicFits
    have N := identity (id : ℕ → ℕ) (digits id)
    have Y := number F 1
    have Z := number F 0
    have D' := (sized_iff _).mp D
    have Q' := (sized_iff _).mp Q
    have R := (sized_iff _).mp (Q.add ((ports_sized D C).add A))
    have K := plus F D' N
    have P := plus F K R
    have U := Layout.uniform (ordinary B) (w := B.toStandard.word) F P R D' N K Z Z
      (plus F (plus F Q' N) Y) Y W
    exact (unary_iff _).mpr (CircuitTMReverse.Uniform.of_computes (WordAlgorithmPair.mk F P U))

theorem ofFrontier_eq (n : ℕ) :
    (ofFrontier B).circuit n =
      FrontierCircuit.interpret ((ordinary B n).circuit (B.toStandard.word n)) :=
  parse_emit _

theorem ofFrontier_answers : (ofFrontier B).answers = B.answers := by
  funext n y
  rw [answers,ofFrontier_eq,answer_eq,FrontierCircuit.Family.answers,B.circuit_eq]
  exact (ordinary B n).exact_output (B.toStandard.word n) y

theorem ofFrontier_size (n : ℕ) :
    ((ofFrontier B).circuit n).length = 3*d n + (B.circuit n).length + 3*n := by
  rw [ofFrontier_eq,B.circuit_eq,FrontierCircuit.interpret_length,
    FrontierCircuit.interpret_length,Layout.size]

end
end OwfCommit.CanonicalCircuit.Family
