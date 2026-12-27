import OwfCommit.Circuits.Ancillas.CostQuery
import OwfCommit.Circuits.Participants.VerifierCostSource

/-!
# Uniform bounds for arbitrary finite sequences of adaptive calls

No compatibility condition between consecutive measurements is needed.
Each query can be chosen adaptively. The size and count bounds are
enough, and the reduction and statement-register costs are charged even
if the sequence is empty.
-/
namespace OwfCommit.FreshAncilla.Family

open ArgumentReduction HamiltonianProtocol MatrixGuess SequentialSoundness
open AdaptiveVerifierQuery (Query)
open CircuitVerifierCost (calls)
open WordAlgorithmGrowth (Poly self const)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2700

variable {K : ReductionModel} {R : Relation} (A : Family)
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

theorem sum_cost {l m s : ℕ} (q : Fin l → Query) (h : ∀ i, A.History (q i))
    (count : l ≤ m) (bound : ∀ i, (q i).round.size ≤ s) :
    (∑ i, A.charge (q i) (h i)) ≤ m * A.unitCost s := by
  calc
    _ ≤ ∑ _i : Fin l, A.unitCost s :=
      Finset.sum_le_sum fun i _ => (A.charge_unit (q i) (h i)).trans (A.unit_mono (bound i))
    _ = l * A.unitCost s := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ count

def graphTime (n h : ℕ) (_ : Graph h) (d : ℕ) :=
  calls P n h * A.unitCost (SimulatorCost.size n h d)

theorem graph_cost (n v : ℕ) (g : Graph v) (d : ℕ) {l : ℕ}
    (q : Fin l → Query) (h : ∀ i, A.History (q i))
    (count : l ≤ calls P n v) (bound : ∀ i, (q i).round.size ≤ SimulatorCost.size n v d) :
    (∑ i, A.charge (q i) (h i)) ≤ A.graphTime P n v g d :=
  A.sum_cost q h count bound

theorem graph_poly (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n h g d, A.graphTime P n h g d ≤ c * (SimulatorCost.size n h d)^k := by
  let r : ℕ × ℕ × ℕ → ℕ := fun i => i.1 + i.2.1 + Nat.clog 2 i.2.2
  have n : Poly r Prod.fst := (self r).mono (by intro i; unfold r; omega)
  have v : Poly r (fun i => i.2.1) := (self r).mono (by intro i; unfold r; omega)
  have a : Poly r (fun i => logSquaredRounds i.1) :=
    ((n.add (const r 1)).pow 2).mono fun i => logSquaredRounds_le i.1
  have e : Poly r (fun i => entries i.2.1) := (v.pow 2).mono fun i =>
    (ProtocolCost.edgeOrder_length _).le.trans (ProtocolCost.card_edges_le _)
  have t := (p.restrict (fun i : ℕ × ℕ × ℕ => i.1)).raise n
  have u := (A.unit_poly.restrict (fun i : ℕ × ℕ × ℕ => r i + 1)).raise
    ((self r).add (const r 1))
  obtain ⟨c,k,h⟩ := (a.mul ((e.mul t).add (const r 2))).mul u
  exact ⟨c,k,fun n v _ d => h (n,v,d)⟩

def effort (n : ℕ) (x : Message) (d : ℕ) :=
  K.graphTime D.program n x + SourceSimulator.registerCost x +
    calls P n (D.target n x).vertices * A.unitCost (CircuitVerifierCost.size D n x d)

theorem effort_poly (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n x d, A.effort D P n x d ≤ c * (SourceSimulator.inputSize n x d)^k := by
  let gt := fun _ : Unit => A.graphTime P
  have gp : SimulatorCost.Polynomial (id : Unit → Unit) gt := fun _ => A.graph_poly P p
  exact (SourceSimulator.registerClock D gt).polynomial gp ()

theorem source_cost (n : ℕ) (x : Message) (d : ℕ) {l : ℕ}
    (q : Fin l → Query) (h : ∀ i, A.History (q i))
    (count : l ≤ calls P n (D.target n x).vertices)
    (bound : ∀ i, (q i).round.size ≤ CircuitVerifierCost.size D n x d) :
    K.graphTime D.program n x + SourceSimulator.registerCost x +
      (∑ i, A.charge (q i) (h i)) ≤ A.effort D P n x d :=
  Nat.add_le_add_left (A.sum_cost q h count bound) _

theorem all_sequences (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ (n : ℕ) (x : Message) (d l : ℕ)
      (q : Fin l → Query) (h : ∀ i, A.History (q i)),
      l ≤ calls P n (D.target n x).vertices →
      (∀ i, (q i).round.size ≤ CircuitVerifierCost.size D n x d) →
      K.graphTime D.program n x + SourceSimulator.registerCost x +
        (∑ i, A.charge (q i) (h i)) ≤ c * (SourceSimulator.inputSize n x d)^k := by
  obtain ⟨c,k,t⟩ := A.effort_poly D P p
  exact ⟨c,k,fun n x d _ q h count bound =>
    (A.source_cost D P n x d q h count bound).trans (t n x d)⟩

end
end OwfCommit.FreshAncilla.Family
