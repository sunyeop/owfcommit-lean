import OwfCommit.Circuits.Printing.Trace
import OwfCommit.Circuits.Printing.Envelope

/-!
# Uniform circuits with a classical basis input

For a public word of length `n`, the wires are arranged as a data register,
`n` basis wires and a work register. The data register starts with the
private input. Its remaining wires and all work wires start at zero. After
the circuit, only the private prefix and the reference are retained.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CHVStartupWirePadding (pairBasis)
open CircuitStandardControl (Block)
open FrontierCircuit (operator operator_eq interpret alphabet isOver)
open CanonicalCircuit (Packet readCircuit readCircuit_iff)
open UniformTuringMachine (Polynomial unary_iff)
open StackProgramUnary (ones)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmPair (pack)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmGrowth (Poly)
open CircuitBasis (publicFits)
open CircuitInverter (sized_iff)
open FiniteGateSet (basis)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/--
Widths and placed gates indexed by public word length. Uniform generation
and resource bounds are separate requirements in `Uniform`.
-/
structure Family where
  data : ℕ → ℕ
  work : ℕ → ℕ
  device : ∀ n, Circuit (data n + (n + work n))

namespace Family
variable (F : Family)

def size (n : ℕ) := F.data n + (n + F.work n) + (F.device n).length

/--
Every circuit uses the fixed gate alphabet and has polynomial size. One
polynomial-time printer on unary `n` emits both widths and a gate
description that parses to the required circuit.
-/
structure Uniform : Prop where
  gates : ∀ n, Circuit.IsOver alphabet (F.device n)
  bounded : Poly id F.size
  printed : ∃ s : ℕ → Message,
    Polynomial id ones (fun n => pack (F.data n) (pack (F.work n) (s n))) ∧
    ∀ n, readCircuit (s n) = some ⟨_,F.device n⟩

def seed {n : ℕ} (x : Bits n) (a : ℕ) :=
  basis (n+a) (Fin.append x (fun _ : Fin a => false))

/--
Return the reduced joint operator on the first `p` qubits and the
untouched reference. The result is `none` exactly when the private input
is wider than the data register.
-/
def run {p n r : ℕ} (x : Bits n) (ρ : JointOperator (2^p) r) :
    Option (JointOperator (2^p) r) :=
  if h : p ≤ F.data n then
    let l := F.data n-p
    let z := seed x (F.work n)
    let e : p + (l+(n+F.work n)) = F.data n + (n+F.work n) :=
      (Nat.add_assoc _ _ _).symm.trans (congrArg (· + (n+F.work n)) (Nat.add_sub_of_le h))
    some (reduce e (operator (F.device n)) (pairBasis l _ (0,z)) ρ)
  else none

def apply {p r : ℕ} (v : Message) (ρ : JointOperator (2^p) r) :=
  F.run v.get ρ

end Family

variable {q : ℕ → ℕ} (B : CircuitStandardControl.Block q)

def board : Family := ⟨q,B.scratch,fun n => interpret (B.gate n)⟩

def serial (n : ℕ) : Packet := ⟨q n+(n+B.scratch n),B.gate n⟩

theorem board_uniform : (board B).Uniform := by
  refine ⟨fun n => isOver _, ?_, fun n => (serial B n).code,?_,?_⟩
  · apply B.polynomial.mono
    intro n
    simp [Family.size,board,FrontierCircuit.interpret_length,
      CircuitStandardControl.Block.size]
  · obtain ⟨Q,A,U⟩ := B.fields
    have D := (sized_iff _).mp Q
    have S := (sized_iff _).mp A
    have N := identity (id : ℕ → ℕ) (digits id)
    have W := plus publicFits D (plus publicFits N S)
    exact (unary_iff _).mpr (CircuitTMReverse.Uniform.of_computes
      (WordAlgorithmPair.mk publicFits D (WordAlgorithmPair.mk publicFits S
        (WordAlgorithmPair.mk publicFits W U))))
  · intro n
    refine readCircuit_iff.mpr ⟨serial B n,rfl,?_⟩
    rw [Packet.placed,Packet.circuit_eq]
    rfl

end
end OwfCommit.PrintedCircuit.Static
