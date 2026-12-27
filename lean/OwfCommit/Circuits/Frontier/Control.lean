import OwfCommit.Circuits.Frontier.Channels
import OwfCommit.Circuits.Uniform.StandardOnline
import OwfCommit.Circuits.Turing.MathlibTMEquivalence

/-!
# Removing classical gate selection before a quantum call

The online generator receives x. A static generator receives just its
unary length. Both are single Mathlib TM0 machines. The input of the
quantum call can be entangled with an arbitrarily large reference.
-/
namespace OwfCommit.FrontierCircuit.Control

open Cslib.Quantum (Circuit)
open FiniteGateSet (RawStep decodeStep)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open WordAlgorithmPair (pack)
open CircuitStandardControl (Operations Block)
open UniformTuringMachine (Polynomial unary_iff transduces_iff)
open WordAlgorithmGrowth (Poly)
open CircuitBasis (input)
open ProverResponseLaw (insert)
open RewindCircuit (extend)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

abbrev Packet := Σ n, Bits n

def encode (w : List RawStep) := serial encodeStep w

structure Online (q : ℕ → ℕ) where
  code : ∀ n, Bits n → List RawStep
  valid : ∀ n x, Legal (q n) (code n x)
  writer : Polynomial (fun x : Packet => x.1) (fun x => List.ofFn x.2)
    (fun x => pack (q x.1) (encode (code x.1 x.2)))

structure Static (q : ℕ → ℕ) where
  extra : ℕ → ℕ
  code : ℕ → List RawStep
  valid : ∀ n, Legal (q n + (n + extra n)) (code n)
  writer : Polynomial id (fun n => List.replicate n true)
    (fun n => pack (q n) (pack (extra n) (encode (code n))))

variable {q : ℕ → ℕ}

def Online.atInput (A : Online q) (n : ℕ) (x : Bits n) : Circuit (q n) :=
  program (q n) (A.code n x)

abbrev Static.wires (B : Static q) (n : ℕ) := q n + (n + B.extra n)

def Static.atSize (B : Static q) (n : ℕ) : Circuit (B.wires n) :=
  program (B.wires n) (B.code n)

def Static.size (B : Static q) (n : ℕ) := B.wires n + (B.atSize n).length

def Online.steps (A : Online q) : Operations q := fun n x =>
  (A.code n x).filterMap (decodeStep (q n))

theorem Online.generated (A : Online q) : CircuitStandardControl.Generated A.steps := by
  have h (n) (x : Bits n) : (A.steps n x).map rawStep = A.code n x :=
    encode_parse _ (A.valid n x)
  apply (transduces_iff CircuitStandardControl.fit).mp
  unfold CircuitStandardControl.describe
  simp only [h]
  exact A.writer

def ofGenerated (W : Operations q) (h : CircuitStandardControl.Generated W) : Online q :=
  ⟨fun n x => (W n x).map rawStep,fun _ _ => legal _,
    (transduces_iff CircuitStandardControl.fit).mpr h⟩

theorem ofGenerated_eq (W : Operations q) (h : CircuitStandardControl.Generated W)
    (n : ℕ) (x : Bits n) :
    (ofGenerated W h).atInput n x = interpret (W n x) := parse_emit _

def Static.block (B : Static q) : Block q where
  scratch := B.extra
  gate n := (B.code n).filterMap (decodeStep (B.wires n))
  uniform := by
    have h (n) : ((B.code n).filterMap (decodeStep (B.wires n))).map rawStep = B.code n :=
      encode_parse _ (B.valid n)
    apply (unary_iff _).mp
    simp only [CircuitStandardControl.layout,h]
    exact B.writer

def ofBlock (B : Block q) : Static q :=
  ⟨B.scratch,fun n => (B.gate n).map rawStep,fun _ => legal _,(unary_iff _).mpr B.uniform⟩

theorem ofBlock_eq (B : Block q) (n : ℕ) :
    (ofBlock B).atSize n = interpret (B.gate n) := parse_emit _

theorem Static.over (B : Static q) (n : ℕ) : Circuit.IsOver alphabet (B.atSize n) := by
  rw [atSize,program_eq]
  exact isOver _

theorem Static.polynomial (B : Static q) : Poly id B.size := by
  apply B.block.polynomial.mono
  intro n
  rw [size,atSize,program_eq,interpret_length]
  exact le_rfl

def Static.place (B : Static q) (n r : ℕ) (x y : Bits n) (ρ : Operator (2^(q n)*r)) :=
  extend r (insert (input (q n) (B.extra n) x)) * ρ *
    (extend r (insert (input (q n) (B.extra n) y)))ᴴ

def Implements (B : Static q) (A : Online q) : Prop :=
  ∀ n x, operator (B.atSize n) * insert (input (q n) (B.extra n) x) =
    insert (input (q n) (B.extra n) x) * operator (A.atInput n x)

theorem implements_iff (B : Static q) (A : Online q) :
    Implements B A ↔ B.block.Implements A.steps := by
  unfold Implements
  simp only [Static.atSize,Online.atInput,program_eq,operator_eq]
  rfl

theorem compile (A : Online q) :
    ∃ B : Static q, Implements B A ∧ Poly id B.size ∧
      ∀ n, Circuit.IsOver alphabet (B.atSize n) := by
  obtain ⟨T,h,_⟩ := CircuitStandardControl.compile A.generated
  refine ⟨ofBlock T,?_,(ofBlock T).polynomial,(ofBlock T).over⟩
  intro n x
  rw [ofBlock_eq,Online.atInput,program_eq,operator_eq,operator_eq]
  exact h n x

theorem joint {B : Static q} {A : Online q} (h : Implements B A)
    (n r : ℕ) (ρ : Bits n → Bits n → Operator (2^(q n)*r)) :
    extend r (operator (B.atSize n)) * (∑ x, ∑ y, B.place n r x y (ρ x y)) *
        (extend r (operator (B.atSize n)))ᴴ =
      ∑ x, ∑ y, B.place n r x y (extend r (operator (A.atInput n x)) *
        ρ x y * (extend r (operator (A.atInput n y)))ᴴ) := by
  simp only [Static.atSize,Online.atInput,program_eq,operator_eq]
  exact ((implements_iff B A).mp h).joint n r ρ

/-- A generated static block can be invoked with only clean auxiliary
wires by an online writer. The returned state includes every work wire. -/
theorem load (B : Static q) :
    ∃ A : Online B.wires, ∀ n (x : Bits n),
      (A.atInput n x).length + B.wires n ≤ n + B.size n ∧
      operator (A.atInput n x) * insert (input (q n) (B.extra n) (fun _ : Fin n => false)) =
        operator (B.atSize n) * insert (input (q n) (B.extra n) x) := by
  refine ⟨ofGenerated B.block.online B.block.generated,?_⟩
  intro n x
  rw [ofGenerated_eq,interpret_length,operator_eq,Static.size,Static.atSize,
    program_eq,interpret_length,operator_eq]
  exact ⟨B.block.program_size n x,B.block.exact_run n x⟩

end
end OwfCommit.FrontierCircuit.Control
