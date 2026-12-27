import OwfCommit.Arguments.Reduction.NPVerifier

/-!
# NP relations decided by deterministic machines

The verifier decides a relation on pairs of binary words. The running time is measured
in the sum of their lengths. A separate polynomial in the statement length bounds every
valid witness.
-/
namespace OwfCommit.MachineNP

open ArgumentReduction UniformWordMachine WordAlgorithmSlice

/-- One finite program halts with a one-bit answer on every encoded pair, even for witnesses
exceeding the balance bound. The answer is true precisely for pairs in `R`. -/
structure Verifier (R : Relation) where
  coefficient : ℕ
  degree : ℕ
  machine : Machine
  balanced : ∀ x w, R x w → w.length ≤ coefficient * (x.length+1)^degree
  decides : ∀ x w : Message, ∃ b t,
    machine.run (x.length+w.length) (joinWords x w) = some ⟨[b],t⟩ ∧
    (b = true ↔ R x w)

/-- A relation is in NP when it has a polynomial witness bound and a polynomial-time
decision procedure. -/
def IsNP (R : Relation) : Prop := Nonempty (Verifier R)

variable {R : Relation}

/-- The public bound on witness length plus one bit for the end delimiter. -/
def width (D : Verifier R) (x : Message) := D.coefficient * (x.length+1)^D.degree + 1

/-- A verifier on certificates of the public width decides `R` on their decoded values. The
last one bit is the delimiter. An all-zero certificate decodes to the empty word. -/
structure Prepared (D : Verifier R) where
  machine : Machine
  decides : ∀ x y : Message, y.length = width D x → ∃ b t,
    machine.run (x.length + width D x) (joinWords x y) = some ⟨[b],t⟩ ∧
    (b = true ↔ R x (CircuitNP.decode y))

end OwfCommit.MachineNP
