import OwfCommit.Simulation.VerifierInput.Walk

/-!
# Exchange two equally sized disjoint blocks of wires

The list visits positions in increasing order. Each pair of addresses
uses three ordinary controlled NOT gates. The logical action is specified
independently by its two intervals and fixes all other coordinates.
-/
namespace OwfCommit.CircuitExchange

open VerifierInputWalk (Steps)
open FiniteGateSet (stepOf)

def triple {p : ℕ} (u v : Fin p) (ne : u ≠ v) : Steps p :=
  [stepOf (.cnot u v ne),stepOf (.cnot v u ne.symm),stepOf (.cnot u v ne)]

variable (p a b l : ℕ) (left : a+l ≤ b) (right : b+l ≤ p)

def lo (j : Fin l) : Fin p := ⟨a + j.val,by omega⟩
def hi (j : Fin l) : Fin p :=
  let _ := left
  ⟨b + j.val,by omega⟩

theorem apart (j : Fin l) : lo p a b l left right j ≠ hi p a b l left right j := by
  intro e
  have addr := congrArg Fin.val e
  change a + j.val = b + j.val at addr
  omega

def word : Steps p := (List.finRange l).flatMap fun j =>
  triple (lo p a b l left right j) (hi p a b l left right j) (apart p a b l left right j)

theorem length : (word p a b l left right).length = 3*l := by
  simp [word,triple,List.length_flatMap,Nat.mul_comm]

def act (x : Bits p) : Bits p := fun i =>
  if h : a ≤ i.val ∧ i.val < a+l then x ⟨b+(i.val-a),by omega⟩
  else if h : b ≤ i.val ∧ i.val < b+l then x ⟨a+(i.val-b),by omega⟩
  else x i

end OwfCommit.CircuitExchange
