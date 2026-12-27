import OwfCommit.Circuits.Adaptive.GraphTrace

/-!
# Worst-case work of the measured prover

There is a separate history for every invocation. The charge bound
allows arbitrary histories at the observed requests, so choosing even
the most expensive path at every invocation is safe. The source path
is tied to both the generated false statement and its private state.
-/
namespace OwfCommit.CircuitAdaptiveGraph.Prover

open CircuitInteractionCost (Trace Request)
open CircuitInteractionCost.Graph (calls)
open WordAlgorithmGrowth
open FiniteGateSet (basis)
open CircuitAdaptiveSource.Source (workspace)
open ArgumentReduction RelationExecution HamiltonianProtocol

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2900

variable {K : ReductionModel} {R : Relation} (A : Prover R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol)

abbrev Record (R : Relation) := (FalseSample R × Bool) × List Request

/-- The first call belongs to the generator. All the remaining calls
are taken from the branch of the very same sampled workspace. -/
theorem split (n : ℕ) (z : Record R) (hz : z ∈ (trace A D P n).law.support) :
    ∃ events, (z.1.2,events) ∈ (branch A D P n z.1.1).law.support ∧
      z.2 = Request.boot :: events := by
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨s,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  obtain ⟨y,hbranch,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨⟨b,l⟩,hl,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbranch
  exact ⟨l,hl,rfl⟩

theorem actual_count (n : ℕ) (z : Record R) (hz : z ∈ (trace A D P n).law.support) :
    z.2.length ≤ 1 + calls P n (D.target n z.1.1.statement).vertices := by
  obtain ⟨l,hl,eq⟩ := split A D P n z hz
  rw [eq,List.length_cons,Nat.add_comm]
  exact Nat.add_le_add_left ((branch A D P n z.1.1).count _ hl) _


def price (n : ℕ) (w : Message) (h : A.later.Log n w) :=
  A.later.gateCharge n w h + (List.ofFn h).length +
    A.later.readCharge n (w ++ List.ofFn h)

theorem price_le (n : ℕ) (w : Message) (h : A.later.Log n w) :
    A.price n w h ≤ A.later.allowance n := by
  apply Nat.add_le_add _ (A.later.read_room n _)
  apply le_trans _ (A.later.gate_room n w h)
  apply Nat.add_le_add_left
  rw [List.length_ofFn]
  omega

def unitCost (n : ℕ) := A.source.time n + A.later.allowance n

inductive Charge (n : ℕ) : Request → ℕ → Prop
  | boot (h : Bits (A.source.records n)) :
      Charge n .boot (A.source.actual n h)
  | observe (v : Message) :
      Charge n (.observe v) (A.later.readCharge n v)
  | invoke (d : ℕ) (v : Message) (h : A.later.Log n v) :
      Charge n (.invoke d v) (A.price n v h)

theorem unit_le {n : ℕ} {q : Request} {t : ℕ} (h : A.Charge n q t) :
    t ≤ A.unitCost n := by
  cases h with
  | boot b =>
    exact (((A.source.actual_le n b).trans (A.source.path_le n b))).trans (Nat.le_add_right _ _)
  | observe v => exact (A.later.read_le n v).trans (Nat.le_add_left _ _)
  | invoke d v b => exact (A.price_le n v b).trans (Nat.le_add_left _ _)

theorem chargeable (n : ℕ) (xs : List Request) :
    ∃ ts, List.Forall₂ (A.Charge n) xs ts := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨ts,h⟩ := ih
    cases x with
    | boot => exact ⟨_ :: ts,.cons (.boot (fun _ => false)) h⟩
    | observe v => exact ⟨_ :: ts,.cons (.observe v) h⟩
    | invoke d v => exact ⟨_ :: ts,.cons (.invoke d v (fun _ => false)) h⟩

theorem sum_le {n : ℕ} {xs : List Request} {ts : List ℕ}
    (h : List.Forall₂ (A.Charge n) xs ts) : ts.sum ≤ xs.length * A.unitCost n := by
  induction h with
  | nil => simp
  | cons p _ ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (A.unit_le p)

def budget (n : ℕ) := A.setup D n + A.count D P n * A.unitCost n

theorem budget_poly (r : Poly id P.rounds) : Poly id (A.budget D P) :=
  (A.setup_poly D).add ((A.count_poly D P r).mul
    (A.source.time_poly.add A.later.allowance_poly))

def Charged (n : ℕ) (z : Record R) : Prop :=
  ∃ i ∈ (A.source.law n).support,
    A.source.statement n i = z.1.1.statement ∧
    workspace (A.source.posterior n i) = z.1.1.prover ∧
    ∃ ts, List.Forall₂ (A.Charge n) z.2
      (A.source.actual n ((basis _).symm i) :: ts)

theorem charged (n : ℕ) (z : Record R) (hz : z ∈ (A.trace D P n).law.support) :
    A.Charged n z := by
  obtain ⟨i,hi,x,ρ,_⟩ := A.source.sample_cost A.falseOnly n _ (A.sample D P n z hz)
  obtain ⟨events,_,eq⟩ := A.split D P n z hz
  obtain ⟨ts,u⟩ := A.chargeable n events
  refine ⟨i,hi,x,ρ,ts,?_⟩
  rw [eq]
  exact .cons (.boot _) u

theorem worst_case (n : ℕ) (z : Record R) (hz : z ∈ (A.trace D P n).law.support)
    (ts : List ℕ) (h : List.Forall₂ (A.Charge n) z.2 ts) :
    K.graphTime D.program n z.1.1.statement + ts.sum ≤ A.budget D P n :=
  Nat.add_le_add (A.bounds D n _ (A.sample D P n z hz)).2.2
    ((A.sum_le h).trans (Nat.mul_le_mul_right _ ((A.trace D P n).count z hz)))

structure Efficient : Prop where
  source : A.source.Cost
  controller : A.later.Cost
  calls : Poly id (A.count D P)
  polynomial : Poly id (A.budget D P)
  correct : ∀ n, (A.trace D P n).law.map (fun z => z.1.2) =
    (runs R).experiment D P A n
  paths : ∀ n z, z ∈ (A.trace D P n).law.support →
    A.Charged n z ∧ ¬ HasWitness R z.1.1.statement ∧
      ¬ Hamiltonian (D.target n z.1.1.statement).graph ∧
      z.2.length ≤ 1 + CircuitInteractionCost.Graph.calls P n
        (D.target n z.1.1.statement).vertices ∧
      ∀ ts, List.Forall₂ (A.Charge n) z.2 ts →
        K.graphTime D.program n z.1.1.statement + ts.sum ≤ A.budget D P n

theorem efficient (p : Poly id P.rounds) : A.Efficient D P := by
  refine ⟨A.source.cost,A.later.cost,A.count_poly D P p,A.budget_poly D P p,A.result D P,?_⟩
  intro n z hz
  obtain ⟨_,_,bad,graph⟩ := A.generated D n _ (A.sample D P n z hz)
  exact ⟨A.charged D P n z hz,bad,graph,A.actual_count D P n z hz,A.worst_case D P n z hz⟩

end
end OwfCommit.CircuitAdaptiveGraph.Prover
