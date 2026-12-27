import OwfCommit.Circuits.Printing.Visits
import OwfCommit.Circuits.Printing.BoxCost

/-!
# Cost of a fixed-window graph prover along the actual request trace

The preparation is charged at the address supplying the statement and
retained state. The standalone classical query and every quantum call
are bounded at the same window size. Their actual costs may depend on
the measured suffix independently at each occurrence of a request.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Station

open ArgumentReduction RelationExecution
open CircuitFreshGraph.Prover (Record)
open CircuitAdaptiveSource.Source (workspace)
open WordAlgorithmGrowth (Poly)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
set_option maxRecDepth 3300

variable {R : Relation} {K : ReductionModel} (A : Station R)
  (B : Panel A.first.circuit) (G : Panel A.later.circuit)
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

def printCost (n : ℕ) : CircuitInteractionCost.Request → ℕ
  | .boot => A.first.total B n
  | .observe _ => A.later.time G n
  | .invoke _ _ => A.later.time G n

def limit (n : ℕ) := A.first.total B n + A.later.time G n

theorem limit_poly : Poly id (A.limit B G) :=
  (A.first.cost B).bound.add (A.later.time_poly G)

theorem extra (n : ℕ) (l : List CircuitInteractionCost.Request) :
    (l.map (A.printCost B G n)).sum ≤ l.length * A.limit B G n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.add_le_add ih ?_
    cases x with
    | boot => exact Nat.le_add_right _ _
    | observe _ => exact Nat.le_add_left _ _
    | invoke _ _ => exact Nat.le_add_left _ _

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
    ∃ b : A.first.Outcome n, A.first.mass n b ≠ 0 ∧
      A.first.statement n b = z.1.1.statement ∧
      workspace (A.first.install.posterior n (A.first.index n b)) = z.1.1.prover ∧
      ∃ ts, List.Forall₂ (A.install.Charge n) z.2
        (A.first.install.actual n (A.first.install.readout n (A.first.index n b)) :: ts) := by
  obtain ⟨i,p,e,q,t⟩ := A.install.charged D P n z hz
  obtain ⟨b,rfl⟩ := (A.first.index n).surjective i
  refine ⟨b,?_,?_,q,t⟩
  · rw [Origin.weight]
    exact p
  · rw [← Origin.read]
    exact e

def bootCost (n : ℕ) (b : A.first.Outcome n) :=
  A.first.firstCost B n +
    A.first.install.actual n (A.first.install.readout n (A.first.index n b))

/-- The window encoder, observation and full panel are charged at each
invocation. A purely classical request uses only the early reader. -/
inductive Charge (n : ℕ) : CircuitInteractionCost.Request → ℕ → Prop
  | boot (b : A.first.Outcome n) : Charge n .boot (A.bootCost B n b)
  | observe (w : Message) :
      Charge n (.observe w) (A.later.earlyCost (A.later.clip n w))
  | invoke (d : ℕ) (w : Message) (h : Bits (A.later.extra (A.later.clip n w))) :
      Charge n (.invoke d w) (A.later.actual G (A.later.clip n w) h)

theorem charge_le {n t : ℕ} {x : CircuitInteractionCost.Request} (h : A.Charge B G n x t) :
    t ≤ A.printCost B G n x := by
  cases h with
  | boot b =>
    exact Nat.add_le_add_left ((A.first.install.actual_le n _).trans
      (A.first.install.path_le n _)) _
  | observe w => exact A.later.first_le G n w
  | invoke d w h => exact A.later.actual_le G (A.later.clip n w) h

theorem sum_le {n : ℕ} {xs : List CircuitInteractionCost.Request} {us : List ℕ}
    (h : List.Forall₂ (A.Charge B G n) xs us) :
    us.sum ≤ (xs.map (A.printCost B G n)).sum := by
  induction h with
  | nil => exact le_rfl
  | cons p _ ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (A.charge_le B G p) ih

theorem actual (n : ℕ) (z : Record R) (hz : z ∈ (A.install.trace D P n).law.support)
    (ts us : List ℕ) (h : List.Forall₂ (A.install.Charge n) z.2 ts)
    (g : List.Forall₂ (A.Charge B G n) z.2 us) :
    K.graphTime D.program n z.1.1.statement + ts.sum + us.sum ≤ A.budget B G D P n :=
  (Nat.add_le_add_left (A.sum_le B G g) _).trans (A.worst B G D P n z hz ts h)

theorem chargeable (n : ℕ) (xs : List CircuitInteractionCost.Request) :
    ∃ us, List.Forall₂ (A.Charge B G n) xs us := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨us,h⟩ := ih
    cases x with
    | boot => exact ⟨_ :: us,.cons (.boot 0) h⟩
    | observe w => exact ⟨_ :: us,.cons (.observe w) h⟩
    | invoke d w => exact ⟨_ :: us,.cons (.invoke d w (fun _ => false)) h⟩

def Supported (n : ℕ) (z : Record R) : Prop :=
  ∃ b : A.first.Outcome n, A.first.mass n b ≠ 0 ∧
    A.first.statement n b = z.1.1.statement ∧
    workspace (A.first.install.posterior n (A.first.index n b)) = z.1.1.prover ∧
    ∃ ts us, List.Forall₂ (A.install.Charge n) z.2
      (A.first.install.actual n (A.first.install.readout n (A.first.index n b)) :: ts) ∧
      List.Forall₂ (A.Charge B G n) z.2 (A.bootCost B n b :: us)

theorem support (n : ℕ) (z : Record R) (hz : z ∈ (A.install.trace D P n).law.support) :
    A.Supported B G n z := by
  obtain ⟨b,p,x,ρ,ts,h⟩ := A.charged D P n z hz
  obtain ⟨events,_,eq⟩ := A.install.split D P n z hz
  obtain ⟨us,g⟩ := A.chargeable B G n events
  refine ⟨b,p,x,ρ,ts,us,h,?_⟩
  rw [eq]
  exact .cons (.boot b) g

theorem result (n : ℕ) :
    (A.install.trace D P n).law.map (fun z => z.1.2) = (games R).experiment D P A n := by
  rw [A.experiment]
  exact A.install.result D P n

structure Cost : Prop where
  first : A.first.Cost B
  later : A.later.Cost G
  efficient : A.install.Efficient D P
  bounded : Poly id (A.budget B G D P)
  result : ∀ n, (A.install.trace D P n).law.map (fun z => z.1.2) = (games R).experiment D P A n
  source : ∀ n z, z ∈ (A.install.trace D P n).law.support → A.Supported B G n z
  time : ∀ n z, z ∈ (A.install.trace D P n).law.support →
    ∀ ts, List.Forall₂ (A.install.Charge n) z.2 ts →
      K.graphTime D.program n z.1.1.statement + ts.sum +
        (z.2.map (A.printCost B G n)).sum ≤ A.budget B G D P n
  measured : ∀ n z, z ∈ (A.install.trace D P n).law.support →
    ∀ ts us, List.Forall₂ (A.install.Charge n) z.2 ts →
      List.Forall₂ (A.Charge B G n) z.2 us →
        K.graphTime D.program n z.1.1.statement + ts.sum + us.sum ≤ A.budget B G D P n

theorem cost (p : Poly id P.rounds) : A.Cost B G D P :=
  ⟨A.first.cost B,A.later.cost G,A.install.efficient D P p,A.polynomial B G D P p,
    A.result D P,A.support B G D P,A.worst B G D P,A.actual B G D P⟩

end
end OwfCommit.PrintedCircuit.Static.Window.Station
