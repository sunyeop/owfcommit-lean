import OwfCommit.Circuits.Printing.SenderCost
import OwfCommit.Circuits.Printing.Prover

/-!
# Cost of native false-instance provers

The initial charge uses the same nonzero measurement that supplies the
statement and surviving memory. Generation, gate reading and execution
are added for the source and each later quantum call appearing in the
actual control trace. The classical start query has no quantum charge.
-/
namespace OwfCommit.PrintedCircuit.Static.Prover

open ArgumentReduction RelationExecution
open CircuitFreshGraph.Prover (Record)
open CircuitAdaptiveSource (request fits)
open CircuitAdaptiveSource.Source (workspace)
open WordAlgorithmGrowth (Poly)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 3100

variable {R : Relation} {K : ReductionModel} (A : Prover R)
  (B : Panel A.source.circuit) (G : Panel A.later.circuit)
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

def printCost (n : ℕ) : CircuitInteractionCost.Request → ℕ
  | .boot => B.run (CircuitAdaptiveSource.request n).length
  | .observe _ => 0
  | .invoke _ v => A.later.printCost G n v

def limit (n : ℕ) := B.run (CircuitAdaptiveSource.request n).length + A.later.ceilingCost G n

theorem limit_poly : Poly id (A.limit B G) :=
  (B.run_poly.compose (a := fun n => (CircuitAdaptiveSource.request n).length) fits).add
    (A.later.limit_poly G)

theorem extra (n : ℕ) (l : List CircuitInteractionCost.Request) :
    (l.map (A.printCost B G n)).sum ≤ l.length * A.limit B G n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.add_le_add ih ?_
    cases x with
    | boot => exact Nat.le_add_right _ _
    | observe _ => exact Nat.zero_le _
    | invoke _ v => exact (A.later.print_le G n v).trans (Nat.le_add_left _ _)

def budget (n : ℕ) :=
  A.install.budget D P n + A.install.count D P n * A.limit B G n

theorem polynomial (p : Poly id P.rounds) : Poly id (A.budget B G D P) :=
  (A.install.budget_poly D P p).add ((A.install.count_poly D P p).mul (A.limit_poly B G))

theorem worst (n : ℕ) (z : Record R)
    (hz : z ∈ (A.install.trace D P n).law.support)
    (ts : List ℕ) (h : List.Forall₂ (A.install.Charge n) z.2 ts) :
    K.graphTime D.program n z.1.1.statement + ts.sum +
      (z.2.map (A.printCost B G n)).sum ≤ A.budget B G D P n :=
  Nat.add_le_add (A.install.worst_case D P n z hz ts h)
    ((A.extra B G n z.2).trans (Nat.mul_le_mul_right _ ((A.install.trace D P n).count z hz)))

theorem charged (n : ℕ) (z : Record R) (hz : z ∈ (A.install.trace D P n).law.support) :
    ∃ b : A.source.Outcome n, A.source.mass n b ≠ 0 ∧
      A.source.statement n b = z.1.1.statement ∧
      workspace (A.source.install.posterior n (A.source.index n b)) = z.1.1.prover ∧
      ∃ ts, List.Forall₂ (A.install.Charge n) z.2
        (A.source.install.actual n (A.source.install.readout n (A.source.index n b)) :: ts) := by
  obtain ⟨i,p,e,q,t⟩ := A.install.charged D P n z hz
  obtain ⟨b,rfl⟩ := (A.source.index n).surjective i
  refine ⟨b,?_,?_,q,t⟩
  · rw [Origin.weight]
    exact p
  · rw [← Origin.read]
    exact e

/--
The installed trace reproduces the acceptance experiment. On each
supported trace a polynomial bound covers graph construction, the prover's
moves and the cost of printing their circuits.
-/
structure Cost : Prop where
  efficient : A.install.Efficient D P
  bounded : Poly id (A.budget B G D P)
  result : ∀ n, (A.install.trace D P n).law.map (fun z => z.1.2) = (runs R).experiment D P A n
  time : ∀ n z, z ∈ (A.install.trace D P n).law.support →
    ∀ ts, List.Forall₂ (A.install.Charge n) z.2 ts →
      K.graphTime D.program n z.1.1.statement + ts.sum +
        (z.2.map (A.printCost B G n)).sum ≤ A.budget B G D P n

theorem cost (p : Poly id P.rounds) : A.Cost B G D P := by
  refine ⟨A.install.efficient D P p,A.polynomial B G D P p,?_,A.worst B G D P⟩
  intro n
  rw [A.experiment]
  exact A.install.result D P n

end
end OwfCommit.PrintedCircuit.Static.Prover
