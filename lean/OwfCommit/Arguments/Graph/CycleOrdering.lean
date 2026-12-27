import OwfCommit.Arguments.Graph.GraphWire
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A vertex ordering for a Hamiltonian cycle

A spanning cycle specified by its edges admits a cyclic ordering of the vertices. The proof
recovers the ordering from a closed walk through the connected graph of degree two.
-/
namespace OwfCommit.CycleOrdering

open HamiltonianProtocol

private def adjacencyGraph {h : ℕ} (C : Cycle h) : SimpleGraph (Fin h) where
  Adj := adjacent C
  symm := ⟨by
    intro u v huv
    by_cases he : u = v
    · simp [adjacent, he] at huv
    · simpa only [adjacent, dite_eq_left he, dite_eq_left (Ne.symm he), Edge.between_swap u v he] using huv⟩
  loopless := ⟨fun u => by simp [adjacent]⟩

private instance {h : ℕ} (C : Cycle h) : DecidableRel (adjacencyGraph C).Adj := by
  intro u v
  change Decidable (adjacent C u v)
  unfold adjacent
  infer_instance

private theorem graph_degree {h : ℕ} {C : Cycle h} (hc : IsCycle C) (v : Fin h) :
    (adjacencyGraph C).degree v = 2 := by
  have hneighbors : (adjacencyGraph C).neighborFinset v = neighbors C v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [SimpleGraph.degree, hneighbors]
  exact hc.2.1 v

private theorem graph_reachable {h : ℕ} {C : Cycle h} {u v : Fin h} {k : ℕ}
    (hv : v ∈ reachable C u k) : (adjacencyGraph C).Reachable u v := by
  induction k generalizing v with
  | zero =>
    have he : v = u := Finset.mem_singleton.mp hv
    subst v
    exact ⟨.nil⟩
  | succ k ih =>
    rw [reachable] at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ih hv
    · obtain ⟨_, w, hw, ha⟩ := Finset.mem_filter.mp hv
      obtain ⟨p⟩ := ih hw
      exact ⟨p.concat ha⟩

private theorem spanning_walk {h : ℕ} {C : Cycle h} (hc : IsCycle C) :
    ∃ (v : Fin h) (p : (adjacencyGraph C).Walk v v), p.IsCycle ∧ ∀ w, w ∈ p.support := by
  let G := adjacencyGraph C
  let v : Fin h := ⟨0, by have := hc.1; omega⟩
  let component := G.connectedComponentMk v
  have hcomp (w : Fin h) : w ∈ component.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff component w).mpr
      (SimpleGraph.ConnectedComponent.sound (graph_reachable (hc.2.2 w v)))
  have hcycles : G.IsCycles := by
    intro w _
    rw [SimpleGraph.ncard_neighborSet, graph_degree hc]
  have hva : (G.neighborSet v).Nonempty := SimpleGraph.degree_pos_iff_nonempty.mp (by
    rw [graph_degree hc]
    decide)
  obtain ⟨p, hp, hsupp⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hcomp v) hva
  exact ⟨v, p, hp, fun w => p.mem_verts_toSubgraph.mp (hsupp ▸ hcomp w)⟩

private theorem walk_order {h : ℕ} {C : Cycle h} {v : Fin h} (p : (adjacencyGraph C).Walk v v)
    (hp : p.IsCycle) (hsupp : ∀ w, w ∈ p.support) :
    ∃ π : Relabeling h, p.length = h ∧ ∀ i : Fin h, π i = p.getVert i.val := by
  let f (i : Fin p.length) := p.getVert i.val
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) he
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hsupp w)
    by_cases hlt : i < p.length
    · exact ⟨⟨i, hlt⟩, hi⟩
    · have hlast : i = p.length := by omega
      subst i
      refine ⟨⟨0, by have := hp.three_le_length; omega⟩, ?_⟩
      simpa [f] using hi
  let e : Fin p.length ≃ Fin h := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hlen : p.length = h := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  exact ⟨(finCongr hlen.symm).trans e, hlen, fun _ => rfl⟩

private theorem ordered_exists {h : ℕ} {C : Cycle h} (hc : IsCycle C) :
    ∃ π : Relabeling h, orderedCycle π = C := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 3 := ⟨h - 3, by have := hc.1; omega⟩
  obtain ⟨v, p, hp, hsupp⟩ := spanning_walk hc
  obtain ⟨π, hlen, hπ⟩ := walk_order p hp hsupp
  have hsucc (i : Fin (m+3)) : adjacent C (π i) (π (i+1)) := by
    rw [hπ, hπ]
    have hval : (i + 1).val = (i.val + 1) % (m+3) := rfl
    have hstep : adjacent C (p.getVert i.val) (p.getVert (i.val+1)) :=
      p.adj_getVert_succ (by rw [hlen]; exact i.isLt)
    by_cases hi : i.val + 1 < m+3
    · rwa [hval, Nat.mod_eq_of_lt hi]
    · have hend : i.val + 1 = m+3 := by have := i.isLt; omega
      have hlast : p.getVert (i.val+1) = v := p.getVert_of_length_le (by omega)
      have hwrap : (i+1).val = 0 := by rw [hval, hend, Nat.mod_self]
      rw [hwrap, SimpleGraph.Walk.getVert_zero]
      simpa only [hlast] using hstep
  have hadj (i j : Fin (m+3)) (ha : (SimpleGraph.cycleGraph (m+3)).Adj i j) :
      adjacent C (π i) (π j) := by
    rcases SimpleGraph.cycleGraph_adj.mp ha with hij | hji
    · have h : i = j + 1 := sub_eq_iff_eq_add'.mp hij
      subst i
      exact SimpleGraph.Adj.symm (show (adjacencyGraph C).Adj _ _ from hsucc j)
    · have h : j = i + 1 := sub_eq_iff_eq_add'.mp hji
      subst j
      exact hsucc i
  have hsub : orderedCycle π ⊆ C := by
    intro e he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp he
    have ha := hadj g.val.1 g.val.2 (Finset.mem_filter.mp hg).2
    rw [adjacent, dite_eq_left (π.injective.ne g.property.ne),
      ← Edge.perm_between π _ _ g.property.ne, Edge.between_endpoints] at ha
    exact ha
  refine ⟨π, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [GraphWire.validCycle_card hc, GraphWire.validCycle_card (orderedCycle_isCycle hc.1 π)]

/-- Choose a vertex ordering for proof use. Honest wire execution can use the edge set directly. -/
noncomputable def chooseOrder (h : ℕ) (C : Cycle h) : Relabeling h :=
  if hc : IsCycle C then (ordered_exists hc).choose else Equiv.refl _

theorem chooseOrder_eq (h : ℕ) (C : Cycle h) (hc : IsCycle C) : orderedCycle (chooseOrder h C) = C := by
  rw [chooseOrder, dite_eq_left hc]
  exact (ordered_exists hc).choose_spec

end OwfCommit.CycleOrdering
