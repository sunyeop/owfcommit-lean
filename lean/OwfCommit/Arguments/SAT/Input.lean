import OwfCommit.Arguments.SAT.Base
import OwfCommit.Machines.WordAlgorithms.Table

/-! Uniform access to the literals and assignment of a polynomial-size CNF.
The query can be a subroutine of a larger computation, including enumeration. -/
namespace OwfCommit.Sat

open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)

variable {X : Type} {v c : X → ℕ}

structure Input (r : X → ℕ) (u : X → Word) (v c : X → ℕ)
    (F : ∀ x, Formula (v x) (c x)) : Prop where
  fits : Fits r u
  vars : Computes r u (digits v)
  clauses : Computes r u (digits c)
  literal : ∀ {Y : Type} (p : Y → X) {m : Y → ℕ} {w : Y → Word}
    (i : ∀ y, Fin (v (p y)+1)) (j : ∀ y, Fin (c (p y))) (b : Y → Bool),
    Fits m w → Poly m (fun y => r (p y)) →
    Computes m w (fun y => u (p y)) →
    Computes m w (digits fun y => (i y).val) → Computes m w (digits fun y => (j y).val) →
    Computes m w (fun y => [b y]) →
    Computes m w (fun y => [F (p y) (i y) (j y) (b y)])

def Values (r : X → ℕ) (u : X → Word) (v : X → ℕ) (s : ∀ x, Assignment (v x)) : Prop :=
  ∀ {Y : Type} (p : Y → X) {m : Y → ℕ} {w : Y → Word} (i : ∀ y, Fin (v (p y)+1)),
    Fits m w → Poly m (fun y => r (p y)) →
    Computes m w (fun y => u (p y)) → Computes m w (digits fun y => (i y).val) →
    Computes m w (fun y => [s (p y) (i y)])

end OwfCommit.Sat
