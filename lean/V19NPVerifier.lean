import V19SatInput

/-! Uniform verification circuits over a padded certificate. Wires are input bits, constants or two-input NAND gates in topological order. -/
namespace OwfCommit.V19NP

open ArgumentReduction V19Sat
open V19StackProofCode V19RoutineProofJoin V19RoutineProofCalc V19RoutineProofGrowth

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

def layer (C : Circuit v) (a : Assignment v) : ℕ → Assignment v
  | 0 => a
  | t+1 => step C (layer C a t)

def run (C : Circuit v) (a : Assignment v) : Assignment v := layer C a (v+1)

def accepts (C : Circuit v) (a : Assignment v) : Bool := run C a (Fin.last v)

/-- The last true bit terminates the certificate. -/
def decode (word : Message) : Message :=
  ((word.reverse.dropWhile (fun b => !b)).drop 1).reverse

def seed (v : ℕ) (w : Message) : Assignment v :=
  fun i => w[i.val]?.getD (i.val == w.length)

def assign (C : Circuit v) (w : Message) : Assignment v := run C (seed v w)

/-- A finite routine computes a wire descriptor when queried with the
statement and an index. The size and input width are computed too. -/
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

/-- Polynomial balance and a uniform polynomial-size verification circuit.
Every raw input has an interpretation, so a malformed certificate cannot
create a spurious yes instance. -/
structure Verifier (R : Relation) where
  size : Message → ℕ
  circuit : ∀ x, Circuit (size x)
  uniform : Uniform size circuit
  balanced : ∀ x w, R x w → w.length < (circuit x).width
  correct : ∀ x (a : Assignment (size x)), accepts (circuit x) a = true ↔
    R x (decode ((List.ofFn a).take (circuit x).width))

def IsNP (R : Relation) : Prop := Nonempty (Verifier R)

end OwfCommit.V19NP
