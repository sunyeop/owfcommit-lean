import OwfCommit.Model.CommitmentGames
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Perm

/-!
# Classical Hamiltonian-cycle challenge checks

Each undirected edge is stored once above the diagonal. The verifier checks
the full relabeled adjacency matrix on challenge zero and the openings for
a spanning cycle on challenge one. The same edge transcript is used in both
checks.
-/

namespace OwfCommit.HamiltonianProtocol

open scoped BigOperators

abbrev Edge (h : ℕ) := { e : Fin h × Fin h // e.1 < e.2 }
abbrev Graph (h : ℕ) := Edge h → Bool
abbrev Cycle (h : ℕ) := Finset (Edge h)
abbrev Relabeling (h : ℕ) := Equiv.Perm (Fin h)

namespace Edge

variable {h : ℕ}

/-- Give two distinct vertices their canonical edge representation. -/
def between (u v : Fin h) (hne : u ≠ v) : Edge h :=
  if huv : u < v then ⟨(u, v), huv⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) hne.symm⟩

theorem between_of_lt {u v : Fin h} (huv : u < v) :
    between u v huv.ne = ⟨(u, v), huv⟩ := by simp [between, huv]

theorem between_swap (u v : Fin h) (hne : u ≠ v) :
    between v u hne.symm = between u v hne := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · simp [between, huv, huv.not_gt]
  · simp [between, hvu, hvu.not_gt]

@[simp] theorem between_endpoints (e : Edge h) :
    between e.val.1 e.val.2 e.property.ne = e := by
  obtain ⟨⟨u, v⟩, huv⟩ := e
  exact between_of_lt huv

def relabel (π : Relabeling h) (e : Edge h) : Edge h :=
  between (π e.val.1) (π e.val.2) (π.injective.ne e.property.ne)

theorem relabel_between (π : Relabeling h) (u v : Fin h) (hne : u ≠ v) :
    Edge.relabel π (between u v hne) = between (π u) (π v) (π.injective.ne hne) := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · rw [between_of_lt huv]
    rfl
  · rw [← between_swap u v hne, between_of_lt hvu]
    exact between_swap (π u) (π v) (π.injective.ne hne)

/-- A permutation of vertices induces a permutation of canonical edges. -/
def perm (π : Relabeling h) : Equiv.Perm (Edge h) where
  toFun := Edge.relabel π
  invFun := Edge.relabel π.symm
  left_inv e := by
    change Edge.relabel π.symm (between _ _ _) = e
    rw [relabel_between]
    simp
  right_inv e := by
    change Edge.relabel π (between _ _ _) = e
    rw [relabel_between]
    simp

@[simp] theorem perm_between (π : Relabeling h) (u v : Fin h) (hne : u ≠ v) :
    perm π (between u v hne) = between (π u) (π v) (π.injective.ne hne) :=
  relabel_between π u v hne

@[simp] theorem perm_symm (π : Relabeling h) : perm π.symm = (perm π).symm := by
  apply Equiv.ext
  intro e
  rfl

theorem perm_trans (π σ : Relabeling h) :
    perm (π.trans σ) = (perm π).trans (perm σ) := by
  apply Equiv.ext
  intro e
  change Edge.relabel (π.trans σ) e =
    Edge.relabel σ (between (π e.val.1) (π e.val.2) (π.injective.ne e.property.ne))
  rw [relabel_between]
  rfl

end Edge

variable {h : ℕ}

/-- The upper-triangular entries in lexicographic order. -/
def edgeOrder (h : ℕ) : List (Edge h) :=
  (List.finRange h).flatMap fun u =>
    (List.finRange h).filterMap fun v =>
      if huv : u < v then some (⟨(u, v), huv⟩ : Edge h) else none

theorem mem_edgeOrder (e : Edge h) : e ∈ edgeOrder h := by
  obtain ⟨⟨u, v⟩, huv⟩ := e
  refine List.mem_flatMap.mpr ⟨u, by simp, List.mem_filterMap.mpr ⟨v, by simp, ?_⟩⟩
  simp [huv]

/-- Pad the lexicographic edge schedule with unused slots up to the public bound. -/
def paddedEdgeSlot {M : ℕ} (bound : (edgeOrder h).length ≤ M) : Edge h ↪ Fin M where
  toFun e := ⟨(edgeOrder h).idxOf e,
    (List.idxOf_lt_length_of_mem (mem_edgeOrder e)).trans_le bound⟩
  inj' := fun _ _ he => (List.idxOf_inj (mem_edgeOrder _)).mp (congrArg Fin.val he)

def relabelGraph (π : Relabeling h) (G : Graph h) : Graph h :=
  fun e => G ((Edge.perm π).symm e)

def relabelCycle (π : Relabeling h) (C : Cycle h) : Cycle h :=
  C.map (Edge.perm π).toEmbedding

theorem relabelCycle_trans (π σ : Relabeling h) (C : Cycle h) :
    relabelCycle (π.trans σ) C = relabelCycle σ (relabelCycle π C) := by
  rw [relabelCycle, relabelCycle, relabelCycle, Edge.perm_trans, Finset.map_map]
  rfl

@[simp] theorem relabelGraph_symm_relabelGraph (π : Relabeling h) (G : Graph h) :
    relabelGraph π.symm (relabelGraph π G) = G := by
  funext e
  simp [relabelGraph]

def adjacent (C : Cycle h) (u v : Fin h) : Prop :=
  if huv : u ≠ v then Edge.between u v huv ∈ C else False

instance (C : Cycle h) (u v : Fin h) : Decidable (adjacent C u v) := by
  unfold adjacent
  infer_instance

def neighbors (C : Cycle h) (u : Fin h) : Finset (Fin h) :=
  Finset.univ.filter fun v => adjacent C u v

/-- Expand the vertices reached from the start by at most the given number
of edges. The verifier uses h expansions on an h-vertex graph. -/
def reachable (C : Cycle h) (start : Fin h) : ℕ → Finset (Fin h)
  | 0 => {start}
  | step + 1 =>
    let reached := reachable C start step
    reached ∪ Finset.univ.filter fun v => ∃ u, u ∈ reached ∧ adjacent C u v

/-- A connected 2-regular spanning subgraph of a simple undirected graph is
a single spanning cycle. Requiring three vertices also rules out empty inputs. -/
def IsCycle (C : Cycle h) : Prop :=
  3 ≤ h ∧ (∀ u, (neighbors C u).card = 2) ∧ ∀ u v, v ∈ reachable C u h

instance (C : Cycle h) : Decidable (IsCycle C) := by
  unfold IsCycle
  infer_instance

def validCycle (C : Cycle h) : Bool := decide (IsCycle C)

/-- The public cycle in increasing vertex order, closed by the last edge to zero. -/
def canonicalCycle (h : ℕ) : Cycle h :=
  Finset.univ.filter fun e => (SimpleGraph.cycleGraph h).Adj e.val.1 e.val.2

theorem adjacent_canonicalCycle (u v : Fin h) :
    adjacent (canonicalCycle h) u v ↔ (SimpleGraph.cycleGraph h).Adj u v := by
  by_cases huv : u = v
  · subst v
    simp [adjacent]
  · rw [adjacent, dite_eq_left huv]
    rcases lt_or_gt_of_ne huv with hh | hh
    · rw [Edge.between_of_lt hh]
      simp [canonicalCycle]
    · rw [← Edge.between_swap u v huv, Edge.between_of_lt hh]
      simp only [canonicalCycle, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ha => ha.symm, fun ha => ha.symm⟩

private theorem walk_mem_reachable {C : Cycle h} {G : SimpleGraph (Fin h)}
    (hC : ∀ u v, G.Adj u v → adjacent C u v) {u v : Fin h} (p : G.Walk u v) :
    v ∈ reachable C u p.length := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => simp [reachable]
  | Hconcat p ha ih =>
    rw [SimpleGraph.Walk.length_concat]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, _, ih, hC _ _ ha⟩))

private theorem reachable_mono (C : Cycle h) (u : Fin h) :
    Monotone (reachable C u) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

theorem canonicalCycle_isCycle (hsize : 3 ≤ h) : IsCycle (canonicalCycle h) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 3 := ⟨h - 3, by omega⟩
  refine ⟨hsize, fun u => ?_, fun u v => ?_⟩
  · have he : neighbors (canonicalCycle (m + 3)) u =
        (SimpleGraph.cycleGraph (m + 3)).neighborFinset u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, neighbors, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact adjacent_canonicalCycle u v
    rw [he]
    exact SimpleGraph.cycleGraph_degree_three_le
  · obtain ⟨p⟩ := SimpleGraph.cycleGraph_preconnected u v
    let path := p.toPath
    have hlen : (path.val.length) ≤ m + 3 := (by
      simpa only [Fintype.card_fin] using path.isPath.length_lt : path.val.length < m + 3).le
    exact reachable_mono _ u hlen (walk_mem_reachable
      (fun _ _ hadj => (adjacent_canonicalCycle _ _).mpr hadj) path.val)

def Contains (G : Graph h) (C : Cycle h) : Prop :=
  ∀ e ∈ C, G e = true

def Hamiltonian (G : Graph h) : Prop :=
  ∃ C : Cycle h, IsCycle C ∧ Contains G C

theorem adjacent_relabel_iff (π : Relabeling h) (C : Cycle h) (u v : Fin h) :
    adjacent (relabelCycle π C) (π u) (π v) ↔ adjacent C u v := by
  by_cases huv : u = v
  · subst v
    simp [adjacent]
  · have hπ : π u ≠ π v := π.injective.ne huv
    rw [adjacent, dite_eq_left hπ, adjacent, dite_eq_left huv, ← Edge.perm_between π u v huv]
    rw [relabelCycle, Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem neighbors_relabel (π : Relabeling h) (C : Cycle h) (u : Fin h) :
    neighbors (relabelCycle π C) (π u) = (neighbors C u).map π.toEmbedding := by
  ext v
  obtain ⟨w, rfl⟩ := π.surjective v
  simpa [neighbors] using adjacent_relabel_iff π C u w

theorem mem_reachable_relabel_iff (π : Relabeling h) (C : Cycle h) (u v : Fin h) (r : ℕ) :
    π v ∈ reachable (relabelCycle π C) (π u) r ↔ v ∈ reachable C u r := by
  induction r generalizing v with
  | zero => simp [reachable, π.injective.eq_iff]
  | succ r ih =>
    simp only [reachable, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine or_congr (ih v) ?_
    constructor
    · rintro ⟨x, hx, ha⟩
      obtain ⟨w, rfl⟩ := π.surjective x
      exact ⟨w, (ih w).mp hx, (adjacent_relabel_iff π C w v).mp ha⟩
    · rintro ⟨w, hw, ha⟩
      exact ⟨π w, (ih w).mpr hw, (adjacent_relabel_iff π C w v).mpr ha⟩

theorem isCycle_relabel_iff (π : Relabeling h) (C : Cycle h) :
    IsCycle (relabelCycle π C) ↔ IsCycle C := by
  constructor
  · intro ⟨hh, hdeg, hreach⟩
    refine ⟨hh, fun u => ?_, fun u v => (mem_reachable_relabel_iff π C u v h).mp
      (hreach (π u) (π v))⟩
    simpa only [neighbors_relabel, Finset.card_map] using hdeg (π u)
  · intro ⟨hh, hdeg, hreach⟩
    refine ⟨hh, fun x => ?_, fun x y => ?_⟩
    · obtain ⟨u, rfl⟩ := π.surjective x
      simpa only [neighbors_relabel, Finset.card_map] using hdeg u
    · obtain ⟨u, rfl⟩ := π.surjective x
      obtain ⟨v, rfl⟩ := π.surjective y
      exact (mem_reachable_relabel_iff π C u v h).mpr (hreach u v)

theorem contains_relabel_iff (π : Relabeling h) (G : Graph h) (C : Cycle h) :
    Contains (relabelGraph π G) (relabelCycle π C) ↔ Contains G C := by
  constructor
  · intro hc e he
    have hm : Edge.perm π e ∈ relabelCycle π C := Finset.mem_map.mpr ⟨e, he, rfl⟩
    simpa [relabelGraph] using hc _ hm
  · intro hc e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    simpa [relabelGraph] using hc f hf

theorem Hamiltonian.relabel {G : Graph h} (he : Hamiltonian G) (π : Relabeling h) :
    Hamiltonian (relabelGraph π G) := by
  obtain ⟨C, hcycle, hcontains⟩ := he
  exact ⟨relabelCycle π C, (isCycle_relabel_iff π C).mpr hcycle,
    (contains_relabel_iff π G C).mpr hcontains⟩

theorem hamiltonian_relabel_iff (π : Relabeling h) (G : Graph h) :
    Hamiltonian (relabelGraph π G) ↔ Hamiltonian G := by
  refine ⟨fun hc => ?_, fun hc => hc.relabel π⟩
  simpa using hc.relabel π.symm

abbrev Commitments (h : ℕ) := Edge h → Transcript

def Commitments.inOrder (t : Commitments h) : List (Edge h × Transcript) :=
  (edgeOrder h).map fun e => (e, t e)

structure FullResponse (h : ℕ) where
  π : Relabeling h
  witness : Edge h → Message

structure CycleResponse (h : ℕ) where
  cycle : Cycle h
  witness : (↥cycle) → Message

def CycleResponse.edgesInOrder (answer : CycleResponse h) : List (Edge h) :=
  (edgeOrder h).filter fun e => e ∈ answer.cycle

def checkFull (P : BitProtocol) (n : ℕ) (G : Graph h) (t : Commitments h)
    (answer : FullResponse h) : Bool :=
  decide (∀ e, P.verify n (t e) (relabelGraph answer.π G e) (answer.witness e) = true)

def checkCycle (P : BitProtocol) (n : ℕ) (t : Commitments h)
    (answer : CycleResponse h) : Bool :=
  validCycle answer.cycle &&
    decide (∀ e : ↥answer.cycle, P.verify n (t e.val) true (answer.witness e) = true)

inductive Response (h : ℕ) where
  | full : FullResponse h → Response h
  | cycle : CycleResponse h → Response h

/-- A malformed or challenge-mismatched response is rejected. -/
def check (P : BitProtocol) (n : ℕ) (G : Graph h) (t : Commitments h) :
    Bool → Option (Response h) → Bool
  | false, some (.full answer) => checkFull P n G t answer
  | true, some (.cycle answer) => checkCycle P n t answer
  | _, _ => false

def honestCommit (P : BitProtocol) (n : ℕ) (G : Graph h) (π : Relabeling h)
    (s : Edge h → Bits (P.senderCoins n)) (r : Edge h → Bits (P.receiverCoins n)) :
    Commitments h :=
  fun e => P.honestTranscript n (relabelGraph π G e) (s e) (r e)

def honestFullResponse (P : BitProtocol) (n : ℕ) (G : Graph h) (π : Relabeling h)
    (s : Edge h → Bits (P.senderCoins n)) (r : Edge h → Bits (P.receiverCoins n)) :
    FullResponse h where
  π := π
  witness e := P.openBit n (relabelGraph π G e) (s e) (honestCommit P n G π s r e)

def honestCycleResponse (P : BitProtocol) (n : ℕ) (G : Graph h) (π : Relabeling h)
    (C : Cycle h) (s : Edge h → Bits (P.senderCoins n)) (r : Edge h → Bits (P.receiverCoins n)) :
    CycleResponse h where
  cycle := relabelCycle π C
  witness e := P.openBit n true (s e.val) (honestCommit P n G π s r e.val)

theorem perfectCompleteness (P : BitProtocol) (correct : PerfectlyCorrect P) (n : ℕ)
    {G : Graph h} {C : Cycle h} (hc : IsCycle C) (hw : Contains G C) (π : Relabeling h)
    (s : Edge h → Bits (P.senderCoins n)) (r : Edge h → Bits (P.receiverCoins n)) :
    check P n G (honestCommit P n G π s r) false (some (.full (honestFullResponse P n G π s r))) =
      true ∧
    check P n G (honestCommit P n G π s r) true (some (.cycle (honestCycleResponse P n G π C s r))) =
      true := by
  constructor
  · apply decide_eq_true
    intro e
    exact correct n (relabelGraph π G e) (s e) (r e)
  · change checkCycle P n _ _ = true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ((isCycle_relabel_iff π C).mpr hc), decide_eq_true ?_⟩
    intro e
    have he := (contains_relabel_iff π G C).mpr hw e.val e.property
    simpa only [honestCommit, honestCycleResponse, he] using correct n true (s e.val) (r e.val)

/-- On a false graph, two accepting responses to the same commitments give
one edge whose full opening is to zero and whose cycle opening is to one. -/
theorem oppositeOpenings_of_jointAcceptance (P : BitProtocol) (n : ℕ)
    {G : Graph h} (hfalse : ¬ Hamiltonian G) (t : Commitments h)
    (full : FullResponse h) (cycle : CycleResponse h)
    (hfull : checkFull P n G t full = true) (hcycle : checkCycle P n t cycle = true) :
    ∃ e : ↥cycle.cycle, relabelGraph full.π G e.val = false ∧
      P.verify n (t e.val) false (full.witness e.val) = true ∧
      P.verify n (t e.val) true (cycle.witness e) = true := by
  have hfullOpen := of_decide_eq_true hfull
  obtain ⟨hvalid, hcycleOpen⟩ := Bool.and_eq_true_iff.mp hcycle
  have hmissing : ∃ e : ↥cycle.cycle, relabelGraph full.π G e.val = false := by
    by_contra hn
    apply hfalse
    apply (hamiltonian_relabel_iff full.π G).mp
    refine ⟨cycle.cycle, of_decide_eq_true hvalid, fun e he => ?_⟩
    exact Bool.eq_true_of_not_eq_false fun hb => hn ⟨⟨e, he⟩, hb⟩
  obtain ⟨e, he⟩ := hmissing
  exact ⟨e, he, by simpa only [he] using hfullOpen e.val, of_decide_eq_true hcycleOpen e⟩

/-- A final branch with a measured full adjacency matrix and a cycle
response. A common slot space accommodates instances of different sizes. -/
structure MeasuredRecord (M : ℕ) where
  vertices : ℕ
  graph : Graph vertices
  falseGraph : ¬ Hamiltonian graph
  transcripts : Commitments vertices
  full : FullResponse vertices
  cycle : CycleResponse vertices
  slot : Edge vertices ↪ Fin M

def MeasuredRecord.jointAccept {M : ℕ} (record : MeasuredRecord M) (P : BitProtocol)
    (n : ℕ) : Bool :=
  checkFull P n record.graph record.transcripts record.full &&
    checkCycle P n record.transcripts record.cycle

/-- The transition is counted only for joint acceptance and an edge whose
full-response bit is zero and whose cycle opening is to one. -/
def MeasuredRecord.edgeConflict {M : ℕ} (record : MeasuredRecord M) (P : BitProtocol)
    (n : ℕ) (i : Fin M) : Bool :=
  record.jointAccept P n &&
    decide (∃ e : ↥record.cycle.cycle, record.slot e.val = i ∧
      relabelGraph record.full.π record.graph e.val = false ∧
      P.verify n (record.transcripts e.val) false (record.full.witness e.val) = true ∧
      P.verify n (record.transcripts e.val) true (record.cycle.witness e) = true)

theorem MeasuredRecord.exists_edgeConflict {M : ℕ} (record : MeasuredRecord M)
    (P : BitProtocol) (n : ℕ) (ha : record.jointAccept P n = true) :
    ∃ i, record.edgeConflict P n i = true := by
  obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨e, hb, hf', hc'⟩ := oppositeOpenings_of_jointAcceptance P n record.falseGraph
    record.transcripts record.full record.cycle hf hc
  refine ⟨record.slot e.val, Bool.and_eq_true_iff.mpr ⟨ha, decide_eq_true ?_⟩⟩
  exact ⟨e, rfl, hb, hf', hc'⟩

/-- Summing over all padded edges covers the joint success mass. The graph,
permutation, commitments and opened responses may be jointly distributed. -/
theorem measuredEdgeCoverage {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P : BitProtocol) (n : ℕ) (record : Ω → MeasuredRecord M) (weight : Ω → ℝ)
    (nonneg : ∀ x, 0 ≤ weight x) :
    (∑ x, if (record x).jointAccept P n = true then weight x else 0) ≤
      ∑ i : Fin M, ∑ x, if (record x).edgeConflict P n i = true then weight x else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hnn (i : Fin M) :
      0 ≤ if (record x).edgeConflict P n i = true then weight x else 0 := by
    split
    · exact nonneg x
    · exact le_rfl
  by_cases hx : (record x).jointAccept P n = true
  · obtain ⟨i, hi⟩ := (record x).exists_edgeConflict P n hx
    rw [ite_eq_left hx]
    have hb := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using hb
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg fun i _ => hnn i

private def prependRelabeling (σ : Relabeling h) : Relabeling h ≃ Relabeling h where
  toFun π := σ.trans π
  invFun π := σ.symm.trans π
  left_inv π := by ext v; simp
  right_inv π := by ext v; simp

private theorem map_uniform_equiv {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  ext p
  rw [PMF.map_apply, tsum_eq_single (e.symm p)]
  · simp
  · intro a ha
    have he : p ≠ e a := fun h => ha (e.eq_symm_apply.mpr h.symm)
    simp [he]

/-- Composing a uniform permutation with a fixed witness relabeling gives
an exact coupling. Relabeled versions of a witness have the same cycle law. -/
theorem uniformRelabel_coupling (σ : Relabeling h) (C : Cycle h) :
    (PMF.uniformOfFintype (Relabeling h)).map (fun π => relabelCycle π (relabelCycle σ C)) =
      (PMF.uniformOfFintype (Relabeling h)).map (fun π => relabelCycle π C) := by
  classical
  let uniform := PMF.uniformOfFintype (Relabeling h)
  calc
    _ = (uniform.map (prependRelabeling σ)).map (fun π => relabelCycle π C) := by
      rw [PMF.map_comp]
      congr 1
      funext π
      exact (relabelCycle_trans σ π C).symm
    _ = _ := by rw [show uniform.map (prependRelabeling σ) = uniform from map_uniform_equiv _]

/-- A witness ordering lists every vertex exactly once around the cycle.
Its disclosed form is the undirected edge set. -/
def orderedCycle (ordering : Relabeling h) : Cycle h :=
  relabelCycle ordering (canonicalCycle h)

theorem orderedCycle_isCycle (hsize : 3 ≤ h) (ordering : Relabeling h) :
    IsCycle (orderedCycle ordering) :=
  (isCycle_relabel_iff _ _).mpr (canonicalCycle_isCycle hsize)

/-- The simulator uses only the number of vertices and a uniform permutation.
Its public cycle has exactly the same law as the image of an ordered witness
under the honest prover's uniformly random relabeling. -/
theorem orderedWitness_uniformCoupling (ordering : Relabeling h) :
    (PMF.uniformOfFintype (Relabeling h)).map (fun π => relabelCycle π (orderedCycle ordering)) =
      (PMF.uniformOfFintype (Relabeling h)).map (fun π => orderedCycle π) :=
  uniformRelabel_coupling ordering (canonicalCycle h)

end OwfCommit.HamiltonianProtocol
