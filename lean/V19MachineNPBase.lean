import V19NPVerifier

/-! The classical machine definition of a polynomially balanced NP relation. -/
namespace OwfCommit.V19MachineNP

open ArgumentReduction V19UniformWordMachine V19RoutineProofSlice

structure Verifier (R : Relation) where
  coefficient : ℕ
  degree : ℕ
  machine : Machine
  balanced : ∀ x w, R x w → w.length ≤ coefficient * (x.length+1)^degree
  decides : ∀ x w : Message, ∃ b t,
    machine.run (x.length+w.length) (joinWords x w) = some ⟨[b],t⟩ ∧
    (b = true ↔ R x w)

def IsNP (R : Relation) : Prop := Nonempty (Verifier R)

variable {R : Relation}

def width (D : Verifier R) (x : Message) := D.coefficient * (x.length+1)^D.degree + 1

/-- A machine on fixed-length certificates can treat any suffix after the last
delimiter as padding, including the all-zero encoding of the empty word. -/
structure Prepared (D : Verifier R) where
  machine : Machine
  decides : ∀ x y : Message, y.length = width D x → ∃ b t,
    machine.run (x.length + width D x) (joinWords x y) = some ⟨[b],t⟩ ∧
    (b = true ↔ R x (V19NP.decode y))

end OwfCommit.V19MachineNP
