import OwfCommit.Arguments.SAT.Base

/-! The adjacency table uses the unary size prefix of the directed graph codec. -/
namespace OwfCommit.Sat
noncomputable section

variable {v c : ℕ}

def Adj (F : Formula v c) (x y : ℕ) : Prop :=
  ∃ a b : Vertex v c, number a = x ∧ number b = y ∧ Arc F a b

open scoped Classical in
def edge (F : Formula v c) (x y : ℕ) : Bool := decide (Adj F x y)

def graph (F : Formula v c) : DirectedHamiltonian.Digraph (lastIndex v c) :=
  fun x y => edge F x.val y.val

def statement (F : Formula v c) : Message := DirectedHamiltonian.encodeGraph (graph F)

end
end OwfCommit.Sat
