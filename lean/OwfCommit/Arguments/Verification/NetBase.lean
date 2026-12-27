import OwfCommit.Arguments.Reduction.NPVerifier

/-! Circuits of constant fan-in over a fixed finite gate alphabet.
The first width wires carry the padded certificate. The remaining wires,
including the designated last wire, are numbered in topological order. -/
namespace OwfCommit.VerifierNetwork

open StackProgramCode WordAlgorithmCalc WordAlgorithmJoin

abbrev Rule (κ ρ : Type) := κ → (ρ → Bool) → Bool

structure Network (κ ρ : Type) where
  width : ℕ
  positive : 0 < width
  last : ℕ
  kind : ℕ → κ
  port : ℕ → ρ → ℕ
  earlier : ∀ i, i ≤ last → ∀ p, port i p < width + i

variable {κ ρ : Type}

def Consistent (f : Rule κ ρ) (N : Network κ ρ) (a : ℕ → Bool) : Prop :=
  ∀ i, i ≤ N.last → a (N.width+i) = f (N.kind i) (fun p => a (N.port i p))

structure Uniform [DecidableEq κ] (N : Message → Network κ ρ) : Prop where
  width : Computes List.length id (digits fun x => (N x).width)
  last : Computes List.length id (digits fun x => (N x).last)
  access : ∀ {X : Type} (x : X → Message) {r : X → ℕ} {u : X → Word} (i : X → ℕ),
    Fits r u → Computes r u x → Computes r u (digits i) → (∀ y, i y ≤ (N (x y)).last) →
    (∀ k, Computes r u (fun y => [decide ((N (x y)).kind (i y) = k)])) ∧
    (∀ p, Computes r u (digits fun y => (N (x y)).port (i y) p))

abbrev Source (ρ : Type) := Sum ρ ℕ

def prior (i : ℕ) : Source ρ → Prop
  | .inl _ => True
  | .inr j => j < i

def read (s : ρ → Bool) (a : ℕ → Bool) : Source ρ → Bool
  | .inl p => s p
  | .inr j => a j

/-- A common fixed-length NAND program for one gate. Addresses are either
inputs of this gate or earlier wires in the same program. -/
structure Template (f : Rule κ ρ) where
  last : ℕ
  nand : κ → ℕ → Bool
  bit : κ → ℕ → Bool
  left : κ → ℕ → Source ρ
  right : κ → ℕ → Source ρ
  earlier : ∀ k i, i ≤ last → nand k i = true → prior i (left k i) ∧ prior i (right k i)
  valid : ∀ k s (a : ℕ → Bool),
    (∀ i, i ≤ last → a i = if nand k i then
        !(read s a (left k i) && read s a (right k i)) else bit k i) →
    a last = f k s

/-- The circuit simulates the network on every initial bit string, including
strings that are not encodings of an actual certificate. -/
structure Realization {κ ρ : Type} (f : Rule κ ρ) (N : Message → Network κ ρ) where
  size : Message → ℕ
  circuit : ∀ x, CircuitNP.Circuit (size x)
  uniform : CircuitNP.Uniform size circuit
  width : ∀ x, (circuit x).width = (N x).width
  correct : ∀ x (s : Sat.Assignment (size x)),
    ∃ a : ℕ → Bool, Consistent f (N x) a ∧
      (∀ i : Fin (size x + 1), i.val < (N x).width → a i.val = s i) ∧
      CircuitNP.accepts (circuit x) s = a ((N x).width + (N x).last)

end OwfCommit.VerifierNetwork
