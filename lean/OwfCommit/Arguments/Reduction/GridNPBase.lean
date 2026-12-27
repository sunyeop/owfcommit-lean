import OwfCommit.Arguments.Verification.NetBase

/-! A column reads the top of all stacks, its left neighbour, itself and
its right neighbour. The alphabet records the finite control. -/
namespace OwfCommit.GridNP

structure System (α : Type) where
  init : Option Bool → α
  update : Bool → α → α → α → α → α
  answer : α → Bool

variable {α : Type}

def evolve (S : System α) (input : Message) : ℕ → ℕ → α
  | 0, j => S.init (input[j]?)
  | t+1, j =>
    let prev := evolve S input t
    S.update (j == 0) (prev 0) (prev (j-1)) (prev j) (prev (j+1))

/-- The clock may run past the halt instruction. -/
def Simulates (P : UniformWordMachine.Program) (S : System α) : Prop :=
  ∀ (t : ℕ) (input : Message) (b : Bool) (k : ℕ), P.run t input = some ⟨[b],k⟩ →
    S.answer (evolve S input t 0) = b

end OwfCommit.GridNP
