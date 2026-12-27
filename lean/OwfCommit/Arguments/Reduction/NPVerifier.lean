import OwfCommit.Arguments.SAT.Input

/-!
# Uniform Boolean circuits for NP verification

Each statement determines a circuit whose input is a padded certificate. The verifier
must decide the relation on the decoded certificate for every input bit pattern.
-/
namespace OwfCommit.CircuitNP

open ArgumentReduction _root_.OwfCommit.Sat
open StackProgramCode WordAlgorithmJoin WordAlgorithmCalc WordAlgorithmGrowth

/-- A circuit with `v + 1` wires. The first `width` wires hold inputs. Each remaining wire
is a constant or the NAND of two earlier wires. The last wire is the output. -/
structure Circuit (v : ℕ) where
  width : ℕ
  positive : 0 < width
  bound : width ≤ v
  nand : Fin (v+1) → Bool
  constant : Fin (v+1) → Bool
  left : Fin (v+1) → Fin (v+1)
  right : Fin (v+1) → Fin (v+1)
  earlier : ∀ i, width ≤ i.val → nand i = true →
    (left i).val < i.val ∧ (right i).val < i.val

variable {v : ℕ}

def step (C : Circuit v) (a : Assignment v) (i : Fin (v+1)) : Bool :=
  if i.val < C.width then a i
  else if C.nand i then !(a (C.left i) && a (C.right i)) else C.constant i

/-- Update all wires in parallel, copying input bits at every step. -/
def layer (C : Circuit v) (a : Assignment v) : ℕ → Assignment v
  | 0 => a
  | t+1 => step C (layer C a t)

/-- One parallel update per wire suffices by the ordering of gate inputs. -/
def run (C : Circuit v) (a : Assignment v) : Assignment v := layer C a (v+1)

def accepts (C : Circuit v) (a : Assignment v) : Bool := run C a (Fin.last v)

/-- Discard trailing zeros and remove the last one bit. If there is no one bit, return the
empty word. -/
def decode (word : Message) : Message :=
  ((word.reverse.dropWhile (fun b => !b)).drop 1).reverse

/-- Write the witness, then a one bit and zero padding, truncated to the available wires. -/
def seed (v : ℕ) (w : Message) : Assignment v :=
  fun i => w[i.val]?.getD (i.val == w.length)

def assign (C : Circuit v) (w : Message) : Assignment v := run C (seed v w)

/-- Uniform routines compute the size and certificate width from the statement. Given a
computable statement and a valid computable wire index, routines also recover the gate
type, constant and two input addresses. -/
structure Uniform (v : Message → ℕ) (C : ∀ x, Circuit (v x)) : Prop where
  size : Computes List.length id (digits v)
  width : Computes List.length id (digits fun x => (C x).width)
  access : ∀ {X : Type} (x : X → Message) {r : X → ℕ} {u : X → Word}
    (i : ∀ p, Fin (v (x p)+1)),
    Fits r u → Computes r u x → Computes r u (digits fun p => (i p).val) →
    Computes r u (fun p => [(C (x p)).nand (i p)]) ∧
    Computes r u (fun p => [(C (x p)).constant (i p)]) ∧
    Computes r u (digits fun p => ((C (x p)).left (i p)).val) ∧
    Computes r u (digits fun p => ((C (x p)).right (i p)).val)

/-- Every valid witness fits with room for the delimiter. On every initial assignment,
acceptance is equivalent to `R` holding for the decoded input prefix. -/
structure Verifier (R : Relation) where
  size : Message → ℕ
  circuit : ∀ x, Circuit (size x)
  uniform : Uniform size circuit
  balanced : ∀ x w, R x w → w.length < (circuit x).width
  correct : ∀ x (a : Assignment (size x)), accepts (circuit x) a = true ↔
    R x (decode ((List.ofFn a).take (circuit x).width))

/-- A polynomially balanced binary relation with a uniform family of verification circuits. -/
def IsNP (R : Relation) : Prop := Nonempty (Verifier R)

end OwfCommit.CircuitNP
