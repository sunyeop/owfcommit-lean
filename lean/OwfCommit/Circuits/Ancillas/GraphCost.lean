import OwfCommit.Circuits.Ancillas.GraphCostShape
import OwfCommit.Circuits.Ancillas.ParticipantCost
import OwfCommit.Circuits.Ancillas.SourceCost

/-!
# Worst-case work of a graph prover with temporary registers

The request sequence contains one preparation and one standalone
observation. The remaining calls are graph operations. Each such call
can use the most expensive measurement history and the associated raw
observer input. The setup cost uses the generated instance itself.
-/
namespace OwfCommit.CircuitFreshGraph.Prover

open CircuitInteractionCost (Request)
open CircuitInteractionCost.Graph (calls)
open WordAlgorithmGrowth
open CircuitAdaptiveSource.Source (workspace)
open AdaptiveVerifier (ceiling ceiling_poly)
open ArgumentReduction RelationExecution HamiltonianProtocol
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2900

variable {K : ReductionModel} {R : Relation} (A : Prover R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol)

abbrev Record (R : Relation) := (FalseSample R × Bool) × List Request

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

def moves (n : ℕ) :=
  logSquaredRounds n * (A.vertices D n ^ 2 * P.rounds n + 1)

theorem moves_poly (p : Poly id P.rounds) : Poly id (A.moves D P) :=
  (A.count_poly D P p).mono fun n => by unfold count moves; omega

theorem shape (n : ℕ) (z : Record R) (hz : z ∈ (trace A D P n).law.support) :
    ∃ xs, z.2 = Request.boot :: .observe (first D n z.1.1.statement) :: xs ∧
      Shape.All (Invocation n) xs ∧ xs.length ≤ A.moves D P n := by
  obtain ⟨l,hl,eq⟩ := A.split D P n z hz
  obtain ⟨xs,hxs,f⟩ := A.branch_shape D P n z.1.1 _ hl
  change l = _ at hxs
  rw [hxs] at eq
  refine ⟨xs,eq,f,?_⟩
  have h := (A.trace D P n).count z hz
  rw [eq,List.length_cons,List.length_cons,count] at h
  unfold moves
  omega

def price (n : ℕ) (w : Message) (h : A.later.Log n w) :=
  A.later.graphCharge n w w h

theorem price_le (n : ℕ) (w : Message) (h : A.later.Log n w) :
    A.price n w h ≤ A.later.allowance n := A.later.graph_le n w w h

inductive Charge (n : ℕ) : Request → ℕ → Prop
  | boot (h : A.source.History n) :
      Charge n .boot (A.source.actual n h)
  | observe (v : Message) :
      Charge n (.observe v) (A.later.readCharge n v)
  | invoke (d : ℕ) (v : Message) (h : A.later.Log n v) :
      Charge n (.invoke d v) (A.price n v h)

theorem invoke_le {n t : ℕ} {q : Request} (ok : Invocation n q) (h : A.Charge n q t) :
    t ≤ A.later.allowance n := by
  cases h with
  | boot _ => exact False.elim ok
  | observe _ => exact False.elim ok
  | invoke d v b => exact A.price_le n v b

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
    (h : List.Forall₂ (A.Charge n) xs ts) (ok : Shape.All (Invocation n) xs) :
    ts.sum ≤ xs.length * A.later.allowance n := by
  induction h with
  | nil => simp
  | cons p _ ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => ok i (List.mem_cons_of_mem _ hi))
      (A.invoke_le (ok _ List.mem_cons_self) p)

def budget (n : ℕ) :=
  A.setup D n + (A.source.time n + (ceiling A.later.observation_poly n +
    A.moves D P n * A.later.allowance n))

theorem budget_poly (p : Poly id P.rounds) : Poly id (A.budget D P) :=
  (A.setup_poly D).add (A.source.time_poly.add ((ceiling_poly A.later.observation_poly).add
    ((A.moves_poly D P p).mul A.later.allowance_poly)))

/-- The generation charge is justified by the same positive-probability
outcome that supplied both the statement and the retained state. -/
def Charged (n : ℕ) (z : Record R) : Prop :=
  ∃ i ∈ (A.source.law n).support,
    A.source.statement n i = z.1.1.statement ∧
    workspace (A.source.posterior n i) = z.1.1.prover ∧
    ∃ ts, List.Forall₂ (A.Charge n) z.2
      (A.source.actual n (A.source.readout n i) :: ts)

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
    K.graphTime D.program n z.1.1.statement + ts.sum ≤ A.budget D P n := by
  obtain ⟨xs,eq,inv,len⟩ := A.shape D P n z hz
  rw [eq] at h
  apply Nat.add_le_add (A.bounds D n _ (A.sample D P n z hz)).2.2
  cases h with
  | cons init more =>
    cases more with
    | cons obs tail =>
      rw [List.sum_cons,List.sum_cons]
      refine Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_)
      · cases init with
        | boot b => exact (A.source.actual_le n b).trans (A.source.path_le n b)
      · cases obs with
        | observe v => exact A.later.read_room n _
      · exact (A.sum_le tail inv).trans (Nat.mul_le_mul_right _ len)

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
  requests : ∀ n z, z ∈ (A.trace D P n).law.support →
    ∃ xs, z.2 = Request.boot :: .observe (first D n z.1.1.statement) :: xs ∧
      Shape.All (Invocation n) xs ∧ xs.length ≤ A.moves D P n

theorem efficient (p : Poly id P.rounds) : A.Efficient D P := by
  refine ⟨A.source.cost,A.later.cost,A.count_poly D P p,A.budget_poly D P p,A.result D P,?_,
    A.shape D P⟩
  intro n z hz
  obtain ⟨_,_,bad,graph⟩ := A.generated D n _ (A.sample D P n z hz)
  exact ⟨A.charged D P n z hz,bad,graph,A.actual_count D P n z hz,A.worst_case D P n z hz⟩

theorem total (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n z, z ∈ (A.trace D P n).law.support →
      ∀ ts, List.Forall₂ (A.Charge n) z.2 ts →
        K.graphTime D.program n z.1.1.statement + ts.sum ≤ c*(n+1)^k := by
  obtain ⟨c,k,H⟩ := A.budget_poly D P p
  exact ⟨c,k,fun n z hz ts h => (A.worst_case D P n z hz ts h).trans (H n)⟩

theorem constructed {d : ℕ → ℕ} {f : FunctionFamily d} (hf : LengthNormalization.Secure f) :
    A.Efficient D (ProtocolConstructionEndpoint.protocol hf) := by
  obtain ⟨E⟩ := (ProtocolConstructionEndpoint.honest_efficiency_correctness_hiding hf).1
  exact A.efficient D _ E.scale.rounds

end
end OwfCommit.CircuitFreshGraph.Prover
