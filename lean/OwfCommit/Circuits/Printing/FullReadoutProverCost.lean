import OwfCommit.Circuits.Printing.FullReadoutTrace
import OwfCommit.Circuits.Printing.FullReadoutCost

/-!
# Worst-case time along the full-read graph trace

The source witness below jointly specifies the false statement and
its private state. Every possible choice of measured suffix at every
later call satisfies the bound, without averaging over the choices.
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

def fullPrintCost (n : ℕ) : CircuitInteractionCost.Request → ℕ
  | .boot => A.first.total B n
  | .observe _ => A.later.fullTime G n
  | .invoke _ _ => A.later.fullTime G n

def fullLimit (n : ℕ) := A.first.total B n + A.later.fullTime G n

theorem fullLimit_poly : Poly id (A.fullLimit B G) :=
  (A.first.cost B).bound.add (A.later.fullTime_poly G)

theorem fullExtra (n : ℕ) (l : List CircuitInteractionCost.Request) :
    (l.map (A.fullPrintCost B G n)).sum ≤ l.length * A.fullLimit B G n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.add_le_add ih ?_
    cases x with
    | boot => exact Nat.le_add_right _ _
    | observe _ => exact Nat.le_add_left _ _
    | invoke _ _ => exact Nat.le_add_left _ _

def fullBudget (n : ℕ) :=
  A.install.setup D n + A.install.count D P n * A.fullLimit B G n

theorem fullBudget_poly (p : Poly id P.rounds) : Poly id (A.fullBudget B G D P) :=
  (A.install.setup_poly D).add ((A.install.count_poly D P p).mul (A.fullLimit_poly B G))

/-- The window encoder, observation and full panel are charged at each
invocation. A purely classical request uses only the early reader. -/
inductive FullCharge (n : ℕ) : CircuitInteractionCost.Request → ℕ → Prop
  | boot (b : A.first.Outcome n) : FullCharge n .boot (A.bootCost B n b)
  | observe (w : Message) :
      FullCharge n (.observe w) (A.later.earlyCost (A.later.clip n w))
  | invoke (d : ℕ) (w : Message) (h : Bits (A.later.extra (A.later.clip n w))) :
      FullCharge n (.invoke d w) (A.later.fullActual G (A.later.clip n w) h)

theorem fullCharge_le {n t : ℕ} {x : CircuitInteractionCost.Request} (h : A.FullCharge B G n x t) :
    t ≤ A.fullPrintCost B G n x := by
  cases h with
  | boot b =>
    exact Nat.add_le_add_left ((A.first.install.actual_le n _).trans
      (A.first.install.path_le n _)) _
  | observe w => exact A.later.fullFirst_le G n w
  | invoke d w h => exact A.later.fullActual_le G (A.later.clip n w) h

theorem fullSum_le {n : ℕ} {xs : List CircuitInteractionCost.Request} {us : List ℕ}
    (h : List.Forall₂ (A.FullCharge B G n) xs us) :
    us.sum ≤ (xs.map (A.fullPrintCost B G n)).sum := by
  induction h with
  | nil => exact le_rfl
  | cons p _ ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (A.fullCharge_le B G p) ih

theorem fullChargeable (n : ℕ) (xs : List CircuitInteractionCost.Request) :
    ∃ us, List.Forall₂ (A.FullCharge B G n) xs us := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨us,h⟩ := ih
    cases x with
    | boot => exact ⟨_ :: us,.cons (.boot 0) h⟩
    | observe w => exact ⟨_ :: us,.cons (.observe w) h⟩
    | invoke d w => exact ⟨_ :: us,.cons (.invoke d w (fun _ => false)) h⟩

def FullSupported (n : ℕ) (z : Record R) : Prop :=
  ∃ b : A.first.Outcome n, A.first.mass n b ≠ 0 ∧
    A.first.statement n b = z.1.1.statement ∧
    workspace (A.first.install.posterior n (A.first.index n b)) = z.1.1.prover ∧
    ∃ us, List.Forall₂ (A.FullCharge B G n) z.2 (A.bootCost B n b :: us)

theorem full_support (n : ℕ) (z : Record R) (hz : z ∈ (Full.trace A D P n).law.support) :
    A.FullSupported B G n z := by
  have mem := Full.supported A n _ (Full.sample A D P n z hz)
  obtain ⟨i,p,x,ρ,_⟩ :=
    A.install.source.sample_cost A.install.falseOnly n _ mem
  obtain ⟨b,rfl⟩ := (A.first.index n).surjective i
  obtain ⟨events,_,eq⟩ := Full.split A D P n z hz
  obtain ⟨us,g⟩ := A.fullChargeable B G n events
  refine ⟨b,?_,?_,ρ,us,?_⟩
  · rw [Origin.weight]
    exact p
  · rw [← Origin.read]
    exact x
  · rw [eq]
    exact .cons (.boot b) g

theorem full_worst (n : ℕ) (z : Record R) (hz : z ∈ (Full.trace A D P n).law.support)
    (us : List ℕ) (h : List.Forall₂ (A.FullCharge B G n) z.2 us) :
    K.graphTime D.program n z.1.1.statement + us.sum ≤ A.fullBudget B G D P n := by
  have mem := Full.supported A n _ (Full.sample A D P n z hz)
  apply Nat.add_le_add (A.install.bounds D n _ mem).2.2
  exact (A.fullSum_le B G h).trans ((A.fullExtra B G n z.2).trans
    (Nat.mul_le_mul_right _ ((Full.trace A D P n).count z hz)))

structure FullCost : Prop where
  first : A.first.Cost B
  later : A.later.FullCost G
  bounded : Poly id (A.fullBudget B G D P)
  result : ∀ n, (Full.trace A D P n).law.map (fun z => z.1.2) = (fullGames R).experiment D P A n
  source : ∀ n z, z ∈ (Full.trace A D P n).law.support → A.FullSupported B G n z
  time : ∀ n z, z ∈ (Full.trace A D P n).law.support →
    ∀ us, List.Forall₂ (A.FullCharge B G n) z.2 us →
      K.graphTime D.program n z.1.1.statement + us.sum ≤ A.fullBudget B G D P n

theorem fullCost (p : Poly id P.rounds) : A.FullCost B G D P :=
  ⟨A.first.cost B,A.later.fullCost G,A.fullBudget_poly B G D P p,
    Full.result A D P,A.full_support B G D P,A.full_worst B G D P⟩

end
end OwfCommit.PrintedCircuit.Static.Window.Station
