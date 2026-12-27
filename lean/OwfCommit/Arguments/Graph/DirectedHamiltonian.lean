import OwfCommit.Arguments.Graph.CycleOrdering
import OwfCommit.Arguments.ArgumentReduction
import Mathlib.Data.List.ProdSigma

/-!
# Directed Hamiltonian cycles as undirected Hamiltonian cycles

Each old vertex becomes a path through three ports. The middle port has
degree two. An old arc leads from its source's last port to its destination's
first port. An undirected Hamiltonian cycle therefore traverses all paths in
the same direction, and choosing its orientation gives a directed witness.
-/

namespace OwfCommit.DirectedHamiltonian

open HamiltonianProtocol

abbrev Digraph (k : ℕ) := Fin (k + 1) → Fin (k + 1) → Bool
abbrev Expanded (k : ℕ) := (k + 1) * 3

def DirectedCycle {k : ℕ} (G : Digraph k) (π : Relabeling (k+1)) : Prop :=
  ∀ i, G (π i) (π (i+1)) = true

def port {k : ℕ} (u : Fin (k+1)) (p : Fin 3) : Fin (Expanded k) :=
  finProdFinEquiv (u, p)

def row {k : ℕ} (z : Fin (Expanded k)) : Fin (k+1) := (finProdFinEquiv.symm z).1
def phase {k : ℕ} (z : Fin (Expanded k)) : Fin 3 := (finProdFinEquiv.symm z).2

@[simp] theorem row_port {k : ℕ} (u : Fin (k+1)) (p : Fin 3) : row (port u p) = u := by
  simp [row, port]

@[simp] theorem phase_port {k : ℕ} (u : Fin (k+1)) (p : Fin 3) :
    phase (port u p) = p := by
  simp [phase, port]

@[simp] theorem port_row_phase {k : ℕ} (z : Fin (Expanded k)) : port (row z) (phase z) = z := by
  exact finProdFinEquiv.apply_symm_apply z

private theorem port_val {k : ℕ} (u : Fin (k+1)) (p : Fin 3) :
    (port u p).val = 3*u.val + p.val := by
  simp [port, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem phase_lt {p : Fin 3} : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by
  have := p.isLt
  omega

private theorem phase_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  rcases phase_lt (p := p) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem port_zero {k : ℕ} : port (0 : Fin (k+1)) 0 = 0 := by
  apply Fin.ext
  simp [port_val]

private theorem port_zero_succ {k : ℕ} (u : Fin (k+1)) : port u 0 + 1 = port u 1 := by
  apply Fin.ext
  have hu := u.isLt
  simp only [Fin.add_def, port_val, Fin.val_zero, Fin.val_one, Fin.val_one']
  have hp : 1 % Expanded k = 1 := Nat.mod_eq_of_lt (by unfold Expanded; omega)
  simp only [hp]
  exact Nat.mod_eq_of_lt (by unfold Expanded; omega)

private theorem port_one_succ {k : ℕ} (u : Fin (k+1)) : port u 1 + 1 = port u 2 := by
  apply Fin.ext
  have hu := u.isLt
  simp only [Fin.add_def, port_val, Fin.val_one, Fin.val_two, Fin.val_one']
  have hp : 1 % Expanded k = 1 := Nat.mod_eq_of_lt (by unfold Expanded; omega)
  simp only [hp]
  exact Nat.mod_eq_of_lt (by unfold Expanded; omega)

private theorem port_two_succ {k : ℕ} (u : Fin (k+1)) :
    port u 2 + 1 = port (u+1) 0 := by
  apply Fin.ext
  have hu := u.isLt
  have hp : 1 % Expanded k = 1 := Nat.mod_eq_of_lt (by unfold Expanded; omega)
  simp only [Fin.add_def, port_val, Fin.val_zero, Fin.val_two, Fin.val_one', hp]
  rw [Nat.add_mod_mod]
  unfold Expanded
  by_cases hlast : u.val + 1 < k+1
  · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega : 3*u.val+2+1 < (k+1)*3)]
    omega
  · have he : u.val+1 = k+1 := by omega
    rw [he, Nat.mod_self, show 3*u.val+2+1 = (k+1)*3 by omega, Nat.mod_self]

def Adj {k : ℕ} (G : Digraph k) (u v : Fin (Expanded k)) : Prop :=
  (row u = row v ∧
    ((phase u = 1 ∧ (phase v = 0 ∨ phase v = 2)) ∨
     (phase v = 1 ∧ (phase u = 0 ∨ phase u = 2)))) ∨
  (phase u = 2 ∧ phase v = 0 ∧ G (row u) (row v) = true) ∨
  (phase v = 2 ∧ phase u = 0 ∧ G (row v) (row u) = true)

instance {k : ℕ} (G : Digraph k) (u v : Fin (Expanded k)) : Decidable (Adj G u v) := by
  unfold Adj
  infer_instance

theorem adj_symm {k : ℕ} {G : Digraph k} {u v : Fin (Expanded k)} :
    Adj G u v ↔ Adj G v u := by
  unfold Adj
  aesop

theorem adj_ne {k : ℕ} {G : Digraph k} {u v : Fin (Expanded k)} (h : Adj G u v) :
    u ≠ v := by
  rintro rfl
  rcases phase_cases (phase u) with hp | hp | hp <;> simp [Adj, hp] at h

def expand {k : ℕ} (G : Digraph k) : Graph (Expanded k) :=
  fun edge => decide (Adj G edge.val.1 edge.val.2)

private theorem edge_expand {k : ℕ} (G : Digraph k) {u v : Fin (Expanded k)} (hne : u ≠ v) :
    expand G (Edge.between u v hne) = true ↔ Adj G u v := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Edge.between_of_lt h]
    simp [expand]
  · rw [← Edge.between_swap u v hne, Edge.between_of_lt h]
    simpa only [expand, decide_eq_true_eq] using (adj_symm (G := G) (u := v) (v := u))

private theorem canonical_adj {k : ℕ} (i j : Fin (Expanded k)) :
    (SimpleGraph.cycleGraph (Expanded k)).Adj i j ↔ i = j+1 ∨ j = i+1 := by
  have h : ((1 : Fin (Expanded k)) : ℕ) = 1 :=
    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by unfold Expanded; omega))
  have hv (z : Fin (Expanded k)) : z.val = 1 ↔ z = 1 := by rw [Fin.ext_iff, h]
  rw [SimpleGraph.cycleGraph_adj', hv, hv,
    sub_eq_iff_eq_add', sub_eq_iff_eq_add']

private theorem contains_iff_steps {k : ℕ} (G : Digraph k) (π : Relabeling (Expanded k)) :
    Contains (expand G) (orderedCycle π) ↔ ∀ i, Adj G (π i) (π (i+1)) := by
  constructor
  · intro h i
    have ha := (canonical_adj i (i+1)).mpr (Or.inr rfl)
    let e := Edge.between i (i+1) ha.ne
    have he : e ∈ canonicalCycle (Expanded k) :=
      (by simpa only [adjacent, dite_eq_left ha.ne] using
        (adjacent_canonicalCycle i (i+1)).mpr ha)
    have hg := h (Edge.perm π e) (Finset.mem_map.mpr ⟨e, he, rfl⟩)
    rwa [Edge.perm_between, edge_expand] at hg
  · intro h e he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp he
    have ha := (Finset.mem_filter.mp hg).2
    change expand G (Edge.perm π g) = true
    rw [← Edge.between_endpoints g, Edge.perm_between, edge_expand]
    rcases (canonical_adj _ _).mp ha with hs | hs
    · rw [hs]
      exact adj_symm.mp (h g.val.2)
    · rw [hs]
      exact h g.val.1

/-- Replace each directed witness vertex by its three ports, in order. -/
def liftOrder {k : ℕ} (π : Relabeling (k+1)) : Relabeling (Expanded k) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr π (Equiv.refl _)).trans finProdFinEquiv)

@[simp] theorem liftOrder_port {k : ℕ} (π : Relabeling (k+1)) (u : Fin (k+1)) (p : Fin 3) :
    liftOrder π (port u p) = port (π u) p := by
  simp [liftOrder, port]

theorem liftOrder_contains {k : ℕ} {G : Digraph k} {π : Relabeling (k+1)}
    (h : DirectedCycle G π) : Contains (expand G) (orderedCycle (liftOrder π)) := by
  apply (contains_iff_steps G _).mpr
  intro i
  obtain ⟨⟨u, p⟩, rfl⟩ := (finProdFinEquiv : Fin (k+1) × Fin 3 ≃ Fin (Expanded k)).surjective i
  change Adj G (liftOrder π (port u p)) (liftOrder π (port u p + 1))
  rcases phase_cases p with rfl | rfl | rfl
  · simp [port_zero_succ, Adj]
  · simp [port_one_succ, Adj]
  · exact Or.inr (Or.inl (by simpa [port_two_succ] using h u))

private theorem adj_middle {k : ℕ} {G : Digraph k} {u : Fin (k+1)} {v : Fin (Expanded k)}
    (h : Adj G (port u 1) v) : v = port u 0 ∨ v = port u 2 := by
  have hv : u = row v ∧ (phase v = 0 ∨ phase v = 2) := by simpa [Adj] using h
  rcases hv with ⟨hr, hp | hp⟩
  · exact Or.inl (by rw [hr, ← hp, port_row_phase])
  · exact Or.inr (by rw [hr, ← hp, port_row_phase])

private theorem adj_last {k : ℕ} {G : Digraph k} {u : Fin (k+1)} {v : Fin (Expanded k)}
    (h : Adj G (port u 2) v) :
    v = port u 1 ∨ (phase v = 0 ∧ G u (row v) = true) := by
  have hv : (u = row v ∧ phase v = 1) ∨ (phase v = 0 ∧ G u (row v) = true) := by
    simpa [Adj] using h
  rcases hv with ⟨hr, hp⟩ | hw
  · exact Or.inl (by rw [hr, ← hp, port_row_phase])
  · exact Or.inr hw

private theorem prev_ne_next {k : ℕ} (i : Fin (Expanded k)) : i-1 ≠ i+1 := by
  intro he
  have hz : (0 : Fin (Expanded k)) = 1+1 := by
    apply add_left_cancel (a := i)
    have hh : (i-1)+1 = (i+1)+1 := congrArg (· + 1) he
    simpa only [add_zero, sub_add_cancel, add_assoc] using hh
  have hv := congrArg Fin.val hz
  have h₁ : 1 % Expanded k = 1 := Nat.mod_eq_of_lt (by unfold Expanded; omega)
  have h₂ : 2 % Expanded k = 2 := Nat.mod_eq_of_lt (by unfold Expanded; omega)
  simp only [Fin.val_zero, Fin.add_def, Fin.val_one', h₁, show 1+1 = 2 by decide, h₂] at hv
  omega

private theorem around_middle {k : ℕ} {G : Digraph k} {π : Relabeling (Expanded k)}
    (steps : ∀ i, Adj G (π i) (π (i+1))) {i : Fin (Expanded k)} {u : Fin (k+1)}
    (hi : π i = port u 1) :
    (π (i-1) = port u 0 ∧ π (i+1) = port u 2) ∨
    (π (i-1) = port u 2 ∧ π (i+1) = port u 0) := by
  have hprev : Adj G (port u 1) (π (i-1)) :=
    hi ▸ adj_symm.mp (by simpa only [sub_add_cancel] using steps (i-1))
  have hnext : Adj G (port u 1) (π (i+1)) := hi ▸ steps i
  have hne : π (i-1) ≠ π (i+1) := π.injective.ne (prev_ne_next i)
  rcases adj_middle hprev with h₀ | h₂ <;> rcases adj_middle hnext with h₀' | h₂'
  · exact (hne (h₀.trans h₀'.symm)).elim
  · exact Or.inl ⟨h₀, h₂'⟩
  · exact Or.inr ⟨h₂, h₀'⟩
  · exact (hne (h₂.trans h₂'.symm)).elim

private theorem input_middle_neighbor {k : ℕ} {G : Digraph k} {π : Relabeling (Expanded k)}
    (steps : ∀ i, Adj G (π i) (π (i+1))) {i : Fin (Expanded k)} {u : Fin (k+1)}
    (hi : π i = port u 0) : π (i-1) = port u 1 ∨ π (i+1) = port u 1 := by
  obtain ⟨j, hj⟩ := π.surjective (port u 1)
  rcases around_middle steps hj with ⟨ha, _⟩ | ⟨_, hb⟩
  · have he := π.injective (hi.trans ha.symm)
    exact Or.inr (by rw [he, sub_add_cancel, hj])
  · have he := π.injective (hi.trans hb.symm)
    exact Or.inl (by rw [he, add_sub_cancel_right, hj])

private theorem orient {k : ℕ} {G : Digraph k} {π : Relabeling (Expanded k)}
    (steps : ∀ i, Adj G (π i) (π (i+1))) :
    ∃ σ : Relabeling (Expanded k), (∀ i, Adj G (σ i) (σ (i+1))) ∧
      σ 0 = port 0 0 ∧ σ 1 = port 0 1 := by
  obtain ⟨i, hi⟩ := π.surjective (port 0 1)
  rcases around_middle steps hi with ⟨hprev, _⟩ | ⟨_, hnext⟩
  · refine ⟨(Equiv.addLeft (i-1)).trans π, fun j => ?_, ?_, ?_⟩
    · change Adj G (π (i-1+j)) (π (i-1+(j+1)))
      simpa only [add_assoc] using steps (i-1+j)
    · change π (i-1+0) = _
      simpa only [add_zero] using hprev
    · change π (i-1+1) = _
      simpa only [sub_add_cancel] using hi
  · refine ⟨(Equiv.subLeft (i+1)).trans π, fun j => ?_, ?_, ?_⟩
    · simpa only [Equiv.trans_apply, Equiv.subLeft_apply, sub_add_eq_sub_sub, sub_add_cancel] using
        adj_symm.mp (steps (i+1-(j+1)))
    · simpa only [Equiv.trans_apply, Equiv.subLeft_apply, sub_zero] using hnext
    · simpa only [Equiv.trans_apply, Equiv.subLeft_apply, add_sub_cancel_right] using hi

private theorem exit_from_middle {k : ℕ} {G : Digraph k} {σ : Relabeling (Expanded k)}
    (steps : ∀ j, Adj G (σ j) (σ (j+1))) {i u : Fin (k+1)}
    (hin : σ (port i 0) = port u 0) (hmid : σ (port i 1) = port u 1) :
    σ (port i 2) = port u 2 := by
  have hprev : port i 1 - 1 = port i 0 := by rw [← port_zero_succ, add_sub_cancel_right]
  rcases around_middle steps hmid with ⟨_, hn⟩ | ⟨hp, _⟩
  · simpa only [port_one_succ] using hn
  · rw [hprev, hin] at hp
    have he := congrArg phase hp
    simp at he

private theorem next_row {k : ℕ} {G : Digraph k} {σ : Relabeling (Expanded k)}
    (steps : ∀ j, Adj G (σ j) (σ (j+1))) {i u : Fin (k+1)}
    (hin : σ (port i 0) = port u 0) (hmid : σ (port i 1) = port u 1) :
    ∃ v : Fin (k+1), σ (port (i+1) 0) = port v 0 ∧ σ (port (i+1) 1) = port v 1 ∧
      G u v = true := by
  have hout := exit_from_middle steps hin hmid
  let z := σ (port (i+1) 0)
  have ha : Adj G (port u 2) z := by
    simpa only [hout, port_two_succ] using steps (port i 2)
  have hphase : phase z = 0 ∧ G u (row z) = true := by
    rcases adj_last ha with he | he
    · have he' : port (i+1) 0 = port i 1 := σ.injective (he.trans hmid.symm)
      have hp := congrArg phase he'
      simp at hp
    · exact he
  have hz : σ (port (i+1) 0) = port (row z) 0 := by
    change z = port (row z) 0
    rw [← hphase.1, port_row_phase]
  have hprev : port (i+1) 0 - 1 = port i 2 := by rw [← port_two_succ, add_sub_cancel_right]
  refine ⟨row z, hz, ?_, hphase.2⟩
  rcases input_middle_neighbor steps hz with hp | hn
  · rw [hprev, hout] at hp
    have hp' := congrArg phase hp
    simp at hp'
  · simpa only [port_zero_succ] using hn

/-- Collapse a spanning cycle of the expanded graph back to a directed cycle. -/
theorem reflect {k : ℕ} {G : Digraph k} (h : Hamiltonian (expand G)) :
    ∃ π, DirectedCycle G π := by
  obtain ⟨C, valid, contained⟩ := h
  let π := CycleOrdering.chooseOrder (Expanded k) C
  have hc : Contains (expand G) (orderedCycle π) :=
    (CycleOrdering.chooseOrder_eq _ _ valid).symm ▸ contained
  obtain ⟨σ, steps, h₀, h₁⟩ := orient ((contains_iff_steps G π).mp hc)
  have hall (j : ℕ) (hj : j < k+1) : ∃ u : Fin (k+1),
      σ (port ⟨j,hj⟩ 0) = port u 0 ∧ σ (port ⟨j,hj⟩ 1) = port u 1 := by
    induction j with
    | zero =>
      change ∃ u, σ (port 0 0) = port u 0 ∧ σ (port 0 1) = port u 1
      refine ⟨0, ?_, ?_⟩
      · simpa only [port_zero] using h₀
      · simpa only [← port_zero_succ, port_zero, zero_add] using h₁
    | succ j ih =>
      let i : Fin (k+1) := ⟨j, by omega⟩
      obtain ⟨u, hin, hmid⟩ := ih i.isLt
      have he : i+1 = ⟨j+1,hj⟩ := by
        apply Fin.ext
        change (j + 1 % (k+1)) % (k+1) = j+1
        rw [Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt hj
      obtain ⟨v, hvin, hvmid, _⟩ := next_row steps hin hmid
      exact ⟨v, he ▸ hvin, he ▸ hvmid⟩
  let f (i : Fin (k+1)) := row (σ (port i 0))
  have hrow (i : Fin (k+1)) : σ (port i 0) = port (f i) 0 ∧
      σ (port i 1) = port (f i) 1 := by
    obtain ⟨u, hin, hmid⟩ := hall i.val i.isLt
    have hf : f i = u := by simp [f, hin]
    simpa only [hf] using And.intro hin hmid
  have hf : Function.Injective f := by
    intro i j he
    have hh := σ.injective ((hrow i).1.trans (he ▸ (hrow j).1.symm))
    simpa only [row_port] using congrArg row hh
  let out := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨out, fun i => ?_⟩
  obtain ⟨v, hvin, _, harc⟩ := next_row steps (hrow i).1 (hrow i).2
  change G (f i) (f (i+1)) = true
  simpa only [f, hvin, row_port] using harc

theorem hamiltonian_expand_iff {k : ℕ} (G : Digraph k) :
    Hamiltonian (expand G) ↔ ∃ π, DirectedCycle G π := by
  refine ⟨reflect, fun ⟨π,hπ⟩ => ⟨orderedCycle (liftOrder π), ?_, liftOrder_contains hπ⟩⟩
  exact orderedCycle_isCycle (by unfold Expanded; omega) _

open ArgumentReduction

abbrev Instance := (k : ℕ) × Digraph k

/-- Return the unary decoding result and the number of list constructors
read, including an end-of-input check on a failed scan. -/
def scanUnary : Message → Option (ℕ × Message) × ℕ
  | [] => (none, 1)
  | false :: tail => (some (0,tail), 1)
  | true :: tail =>
    let p := scanUnary tail
    (p.1.map fun (k,rest) => (k+1,rest), p.2+1)

@[simp] theorem scanUnary_result (word : Message) : (scanUnary word).1 = GraphWire.readUnary word := by
  induction word with
  | nil => rfl
  | cons b tail ih => cases b <;> simp [scanUnary, GraphWire.readUnary, ih]

theorem scanUnary_work (word : Message) : (scanUnary word).2 ≤ word.length+1 := by
  induction word with
  | nil => decide
  | cons b tail ih =>
    cases b
    · simp [scanUnary]
    · exact Nat.add_le_add_right ih 1

private theorem unary_suffix {word : Message} {j : ℕ} {tail : Message}
    (h : GraphWire.readUnary word = some (j,tail)) : tail.length ≤ word.length := by
  induction word generalizing j tail with
  | nil => simp [GraphWire.readUnary] at h
  | cons b w ih =>
    cases b with
    | false =>
      simp only [GraphWire.readUnary, Option.some.injEq, Prod.mk.injEq] at h
      simp only [← h.2, List.length_cons]
      omega
    | true =>
      cases hs : GraphWire.readUnary w with
      | none => simp [GraphWire.readUnary, hs] at h
      | some p =>
        obtain ⟨k,t⟩ := p
        simp only [GraphWire.readUnary, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ (ih hs).trans (Nat.le_succ _)

def encodeGraph {k : ℕ} (G : Digraph k) : Message :=
  List.replicate k true ++ false :: List.ofFn (fun j : Fin ((k+1)*(k+1)) =>
    let (u, v) := finProdFinEquiv.symm j
    G u v)

/-- Read one entry of a graph table and charge each visited list cell. -/
def scanArc : Message → ℕ → Bool × ℕ
  | [], _ => (false,1)
  | b :: _, 0 => (b,1)
  | _ :: tail, i+1 =>
    let p := scanArc tail i
    (p.1,p.2+1)

@[simp] theorem scanArc_result (word : Message) (i : ℕ) :
    (scanArc word i).1 = word[i]?.getD false := by
  induction word generalizing i with
  | nil => cases i <;> rfl
  | cons b tail ih => cases i <;> simp [scanArc, ih]

theorem scanArc_work (word : Message) (i : ℕ) : (scanArc word i).2 ≤ word.length+1 := by
  induction word generalizing i with
  | nil => simp [scanArc]
  | cons b tail ih =>
    cases i with
    | zero => simp [scanArc]
    | succ i => exact Nat.add_le_add_right (ih i) 1

private def arcsFrom {k : ℕ} (word : Message) : Digraph k :=
  fun u v => (scanArc word (finProdFinEquiv (u,v)).val).1

/-- Read the number of vertices minus one, then the row-major matrix.
Malformed inputs produce a fixed one-vertex graph with no arc. -/
def decodeGraph (word : Message) : Instance :=
  match (scanUnary word).1 with
  | some (k, arcs) =>
    if arcs.length = (k+1)*(k+1) then ⟨k, arcsFrom arcs⟩ else ⟨0, fun _ _ => false⟩
  | none => ⟨0, fun _ _ => false⟩

@[simp] theorem decodeGraph_encodeGraph {k : ℕ} (G : Digraph k) :
    decodeGraph (encodeGraph G) = ⟨k, G⟩ := by
  simp only [decodeGraph, scanUnary_result, encodeGraph, GraphWire.readUnary_prefix,
    List.length_ofFn, ite_true]
  congr
  funext u v
  have hi : (finProdFinEquiv (u,v)).val <
      (List.ofFn (fun j : Fin ((k+1)*(k+1)) => G (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm j).2)).length := by simp only [List.length_ofFn]; exact Fin.isLt _
  rw [arcsFrom, scanArc_result, List.getElem?_eq_getElem hi, List.getElem_ofFn]
  simp only [Option.getD_some, Fin.eta, Equiv.symm_apply_apply]

private theorem unary_lt {word : Message} {k : ℕ} {rest : Message}
    (h : GraphWire.readUnary word = some (k, rest)) : k < word.length := by
  induction word generalizing k rest with
  | nil => simp [GraphWire.readUnary] at h
  | cons b tail ih =>
    cases b with
    | false => simp [GraphWire.readUnary] at h; simp [← h.1]
    | true =>
      cases he : GraphWire.readUnary tail with
      | none => simp [GraphWire.readUnary, he] at h
      | some acc =>
        obtain ⟨j, suffix⟩ := acc
        simp [GraphWire.readUnary, he] at h
        have ht := ih he
        simp only [List.length_cons]
        omega

theorem decoded_size (word : Message) : (decodeGraph word).1 ≤ word.length := by
  unfold decodeGraph
  rw [scanUnary_result]
  split
  · rename_i k arcs h
    split
    · exact (unary_lt h).le
    · exact Nat.zero_le _
  · exact Nat.zero_le _

private def encodePosition {h : ℕ} (i : Fin h) : Message :=
  List.replicate i.val true ++ [false]

private def parsePosition (h : ℕ) (x : Message) : Option (Fin h × Message) := do
  let (i,tail) ← GraphWire.readUnary x
  if hi : i < h then some (⟨i,hi⟩,tail) else none

private theorem parsePosition_append {h : ℕ} (i : Fin h) (tail : Message) :
    parsePosition h (encodePosition i ++ tail) = some (i, tail) := by
  simp [encodePosition, parsePosition, List.append_assoc, i.isLt]

private def scanPosition (h : ℕ) (x : Message) : Option (Fin h × Message) × ℕ :=
  let p := scanUnary x
  ((p.1.bind fun (i,tail) => if hi : i < h then some (⟨i,hi⟩,tail) else none), p.2+1)

private theorem scanPosition_work (h : ℕ) (x : Message) :
    (scanPosition h x).2 ≤ x.length+2 :=
  Nat.add_le_add_right (scanUnary_work x) 1

private theorem scanPosition_suffix {h : ℕ} {x tail : Message} {i : Fin h}
    (he : (scanPosition h x).1 = some (i,tail)) : tail.length ≤ x.length := by
  obtain ⟨⟨k,suffix⟩, hu, hs⟩ := Option.bind_eq_some_iff.mp he
  have hh : GraphWire.readUnary x = some (k,suffix) := by simpa [scanUnary_result] using hu
  by_cases hk : k < h
  · have heq : suffix = tail := congrArg Prod.snd (Option.some.inj
      (by simpa only [dite_eq_left hk] using hs))
    exact heq ▸ unary_suffix hh
  · simp [hk] at hs

private def scanImages (h : ℕ) : (m : ℕ) → Message → Option ((Fin m → Fin h) × Message) × ℕ
  | 0, x => (some (Fin.elim0,x),1)
  | m+1, x =>
    let p := scanPosition h x
    match p.1 with
    | none => (none,p.2+1)
    | some (i,tail) =>
      let q := scanImages h m tail
      (q.1.map fun (v, rest) => (Fin.cons i v, rest), p.2+q.2+1)

private theorem scanImages_result (h m : ℕ) (x : Message) :
    (scanImages h m x).1 = GraphWire.parseVector (parsePosition h) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hp : (scanPosition h x).1 = parsePosition h x := by simp [scanPosition, parsePosition]
    unfold scanImages GraphWire.parseVector
    dsimp only
    rw [hp]
    cases he : parsePosition h x with
    | none => rfl
    | some p =>
      obtain ⟨i,tail⟩ := p
      simp only [ih]
      change (GraphWire.parseVector (parsePosition h) m tail).map _ =
        (GraphWire.parseVector (parsePosition h) m tail).bind _
      cases GraphWire.parseVector (parsePosition h) m tail <;> rfl

private theorem scanImages_work (h m : ℕ) (x : Message) :
    (scanImages h m x).2 ≤ (m+1)*(x.length+3) := by
  induction m generalizing x with
  | zero => simp [scanImages]
  | succ m ih =>
    have hb := scanPosition_work h x
    unfold scanImages
    dsimp only
    split
    · simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
        (show (scanPosition h x).2 + 1 ≤ (m+1)*(x.length+3) + (x.length+3) by omega)
    · rename_i i tail ht
      have hs := scanPosition_suffix ht
      have hr := (ih tail).trans (Nat.mul_le_mul_left (m+1) (Nat.add_le_add_right hs 3))
      change (scanPosition h x).2 + (scanImages h m tail).2 + 1 ≤ (m+1+1)*(x.length+3)
      rw [Nat.succ_mul]
      omega

private def checkPairs {h : ℕ} (f : Fin h → Fin h) : List (Fin h × Fin h) → Bool × ℕ
  | [] => (true,1)
  | (i,j) :: tail =>
    if f i = f j ∧ i ≠ j then (false,1) else
      let q := checkPairs f tail
      (q.1,q.2+1)

private theorem checkPairs_correct {h : ℕ} (f : Fin h → Fin h) (pairs : List (Fin h × Fin h)) :
    (checkPairs f pairs).1 = true ↔
      ∀ p ∈ pairs, f p.1 = f p.2 → p.1 = p.2 := by
  induction pairs with
  | nil => simp [checkPairs]
  | cons p tail ih =>
    obtain ⟨i,j⟩ := p
    simp [checkPairs, List.mem_cons]
    aesop

private theorem checkPairs_work {h : ℕ} (f : Fin h → Fin h) (pairs : List (Fin h × Fin h)) :
    (checkPairs f pairs).2 ≤ pairs.length+1 := by
  induction pairs with
  | nil => simp [checkPairs]
  | cons p tail ih =>
    obtain ⟨i,j⟩ := p
    unfold checkPairs
    split <;> simp_all

private def allPairs (h : ℕ) : List (Fin h × Fin h) := (List.finRange h).product (List.finRange h)

private theorem is_order {h : ℕ} (f : Fin h → Fin h) :
    (checkPairs f (allPairs h)).1 = true ↔ Function.Injective f := by
  rw [checkPairs_correct]
  constructor
  · intro hc i j he
    exact hc (i,j) (by simp [allPairs]) he
  · intro hi p _ he
    exact hi he

private def inversePosition {h : ℕ} (f : Fin h → Fin h) (y : Fin h) : Fin h :=
  ((List.finRange h).find? fun i => f i == y).getD y

private theorem inversePosition_right {h : ℕ} {f : Fin h → Fin h}
    (hf : Function.Surjective f) (y : Fin h) : f (inversePosition f y) = y := by
  unfold inversePosition
  cases he : (List.finRange h).find? (fun i => f i == y) with
  | some i =>
    have hi : (f i == y) = true := List.find?_some (p := fun j => f j == y) he
    exact beq_iff_eq.mp hi
  | none =>
    obtain ⟨i,rfl⟩ := hf y
    have hi := List.find?_eq_none.mp he i (by simp)
    simp at hi

private def checkedOrder {h : ℕ} (f : Fin h → Fin h) (hf : Function.Injective f) : Relabeling h :=
  let inv := inversePosition_right (Finite.surjective_of_injective hf)
  ⟨f, inversePosition f, fun i => hf (inv (f i)), inv⟩

/-- Encode the directed order by unary images with one terminator per
vertex. The number of images comes from the public graph. -/
def encodeOrder {k : ℕ} (π : Relabeling (k+1)) : Message :=
  GraphWire.encodeVector encodePosition π

/-- Count the executed image parser steps and pair-check steps. The cost
charges both image lookups per visited pair, and leaves the inverse
permutation as a finite lookup algorithm. -/
def scanOrder (k : ℕ) (word : Message) : Option (Relabeling (k+1)) × ℕ :=
  let p := scanImages (k+1) (k+1) word
  match p.1 with
  | some (f,[]) =>
    let pairs := checkPairs f (allPairs (k+1))
    (if h : pairs.1 = true then some (checkedOrder f ((is_order f).mp h)) else none,
      p.2 + (2*(k+1)+1)*pairs.2 + 1)
  | _ => (none,p.2+1)

def decodeOrder (k : ℕ) (word : Message) : Option (Relabeling (k+1)) :=
  (scanOrder k word).1

@[simp] theorem decodeOrder_encodeOrder {k : ℕ} (π : Relabeling (k+1)) :
    decodeOrder k (encodeOrder π) = some π := by
  have hparse : (scanImages (k+1) (k+1) (encodeOrder π)).1 = some (⇑π,[]) := by
    rw [scanImages_result, encodeOrder]
    simpa only [List.append_nil] using
      GraphWire.parseVector_append encodePosition (parsePosition _) parsePosition_append (⇑π) []
  have hperm := (is_order (⇑π)).mpr π.injective
  unfold decodeOrder scanOrder
  dsimp only
  rw [hparse]
  simp only [hperm, dite_true]
  exact congrArg some (Equiv.ext fun _ => rfl)

theorem scanOrder_work (k : ℕ) (word : Message) :
    (scanOrder k word).2 ≤ (k+2)*(word.length+3)+(2*(k+1)+1)*((k+1)^2+1)+1 := by
  have hscan := scanImages_work (k+1) (k+1) word
  unfold scanOrder
  dsimp only
  split
  · rename_i f h
    have hpair := checkPairs_work f (allPairs (k+1))
    have hlen : (allPairs (k+1)).length = (k+1)^2 := by
      change ((List.finRange (k+1)) ×ˢ (List.finRange (k+1))).length = (k+1)^2
      rw [List.length_product]
      simp [pow_two]
    exact Nat.add_le_add_right (Nat.add_le_add hscan
      (Nat.mul_le_mul_left _ (hlen ▸ hpair))) _
  · exact Nat.add_le_add_right (hscan.trans (Nat.le_add_right _ _)) _

/-- Directed Hamiltonian cycle as a binary relation, with a supplied cyclic
order as its witness. -/
def relation : Relation := fun x w =>
  let ⟨k,G⟩ := decodeGraph x
  (decodeOrder k w).elim False (DirectedCycle G)

theorem relation_encoded {k : ℕ} {G : Digraph k} {π : Relabeling (k+1)} :
    relation (encodeGraph G) (encodeOrder π) ↔ DirectedCycle G π := by
  unfold relation
  rw [decodeGraph_encodeGraph]
  simp

private def graphInstance (x : Message) : GraphInstance :=
  ⟨Expanded (decodeGraph x).1, expand (decodeGraph x).2⟩

private def translatedOrder (x w : Message) : Option (Relabeling (graphInstance x).vertices) :=
  (decodeOrder (decodeGraph x).1 w).map liftOrder

/-- A list-cell and elementary index-operation budget for the unary scan,
the matrix length check, and a dense walk over all possible expanded pairs.
Each pair reserves two matrix reads and the fixed port arithmetic. -/
def graphClock (x : Message) : ℕ :=
  (scanUnary x).2 + x.length + 2 + (Expanded (decodeGraph x).1)^2 * (2*x.length+12)

/-- Add the counted order parser and pair checks. The remaining budget
allows enumerating all comparison pairs, followed by materializing the
expanded ordering and its inverse via finite scans. -/
def witnessClock (x w : Message) : ℕ :=
  let k := (decodeGraph x).1
  graphClock x + (scanOrder k w).2 + (k+1)^2 + 6*(Expanded k)^3 + 2

theorem graphClock_polynomial (n : ℕ) (x : Message) :
    graphClock x ≤ 112*(n+x.length+1)^3 := by
  let t := n+x.length+1
  have ht : 1 ≤ t := by omega
  have hpow : t ≤ t^3 := by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)
  have hk := decoded_size x
  have hu : (scanUnary x).2 ≤ t := (scanUnary_work x).trans (by omega)
  have hv : Expanded (decodeGraph x).1 ≤ 3*t := by unfold Expanded; omega
  have ha : 2*x.length+12 ≤ 12*t := by omega
  calc
    graphClock x ≤ t + x.length + 2 + (3*t)^2*(12*t) :=
      add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hu _) _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) ha)
    _ ≤ 112*t^3 := by nlinarith only [hpow, ht, show x.length+1 ≤ t by omega]

theorem witnessClock_polynomial (n : ℕ) (x w : Message) :
    witnessClock x w ≤ 290*(n+x.length+w.length+1)^3 := by
  let t := n+x.length+w.length+1
  let k := (decodeGraph x).1
  have ht : 1 ≤ t := by omega
  have hp : t ≤ t^3 := by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)
  have hp₂ : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
  have hk : k ≤ x.length := decoded_size x
  have hv : Expanded k ≤ 3*t := by unfold Expanded; omega
  have hg : graphClock x ≤ 112*t^3 := by
    simpa only [t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      graphClock_polynomial (n+w.length) x
  have hi : k+2 ≤ 2*t := by omega
  have hj : w.length+3 ≤ 3*t := by omega
  have ha : 2*(k+1)+1 ≤ 3*t := by omega
  have hb : (k+1)^2 ≤ t^2 := Nat.pow_le_pow_left (by omega) _
  have hc : (k+1)^2+1 ≤ 2*t^2 := by
    have hpos : 1 ≤ t^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    omega
  have hs : (scanOrder k w).2 ≤ (2*t)*(3*t)+(3*t)*(2*t^2)+1 := by
    apply (scanOrder_work k w).trans
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hi hj) (Nat.mul_le_mul ha hc)) _
  have hl : 6*(Expanded k)^3 ≤ 6*(3*t)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
  calc
    witnessClock x w ≤ 112*t^3 + ((2*t)*(3*t)+(3*t)*(2*t^2)+1) + t^2 +
        6*(3*t)^3 + 2 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hg hs) hb) hl) _
    _ ≤ 290*t^3 := by nlinarith only [hp, hp₂, ht]

def model : ReductionModel where
  Program := Unit
  graph _ _ := graphInstance
  ordering _ _ := translatedOrder
  graphTime _ _ := graphClock
  witnessTime _ _ := witnessClock

/-- A concrete witness-preserving reduction from binary directed Hamiltonian
cycle to the graph used by the argument verifier. -/
def reduction : WitnessPreservingReduction model relation where
  program := ()
  graphPolynomial := ⟨112, 3, graphClock_polynomial⟩
  witnessPolynomial := ⟨290, 3, witnessClock_polynomial⟩
  vertexBound := ⟨3, 1, fun n x => by
    have hs := decoded_size x
    change Expanded (decodeGraph x).1 ≤ _
    unfold Expanded
    simp only [pow_one]
    omega⟩
  enoughVertices := fun _ x => by
    change 3 ≤ Expanded (decodeGraph x).1
    unfold Expanded
    omega
  reflect := fun _ x hx => by
    obtain ⟨π, hπ⟩ := reflect hx
    exact ⟨encodeOrder π, by simpa [relation] using hπ⟩
  preserve := fun _ x w hw => by
    cases he : decodeOrder (decodeGraph x).1 w with
    | none => simp [relation, he] at hw
    | some π =>
      exact ⟨liftOrder π, by simp only [model, translatedOrder, he]; rfl,
        liftOrder_contains (by simpa [relation, he] using hw)⟩

/-- An upstream witness-preserving compiler can target the directed wire
format. Its bounds cover both the running time and the lengths of the
words it passes to the next stage. -/
structure BinaryCompiler (R : Relation) where
  statement : ℕ → Message → Message
  witness : ℕ → Message → Message → Message
  statementTime : ℕ → Message → ℕ
  witnessTime : ℕ → Message → Message → ℕ
  statementBound : ∃ C d : ℕ, ∀ n x,
    n + (statement n x).length + 1 + statementTime n x ≤ C*(n+x.length+1)^d
  witnessBound : ∃ C d : ℕ, ∀ n x w,
    n + (statement n x).length + (witness n x w).length + 1 + witnessTime n x w ≤
      C*(n+x.length+w.length+1)^d
  reflect : ∀ n x, HasWitness relation (statement n x) → HasWitness R x
  preserve : ∀ n x w, R x w → relation (statement n x) (witness n x w)

namespace BinaryCompiler

variable {R : Relation} (C : BinaryCompiler R)

/-- Run the upstream encoder and then the concrete port expansion. -/
def model : ReductionModel where
  Program := Unit
  graph _ n x := reduction.target n (C.statement n x)
  ordering _ n x w := reduction.translate n (C.statement n x) (C.witness n x w)
  graphTime _ n x := C.statementTime n x + graphClock (C.statement n x)
  witnessTime _ n x w :=
    C.witnessTime n x w + witnessClock (C.statement n x) (C.witness n x w)

private theorem clock_compose {s t a b A k B l : ℕ} (hs : 1 ≤ s)
    (hat : t+a ≤ A*s^k) (hbt : b ≤ B*t^l) :
    a+b ≤ (A+B*A^l)*s^(max k (k*l)) := by
  have ha : a ≤ A*s^k := (Nat.le_add_left a t).trans hat
  have ht : t ≤ A*s^k := (Nat.le_add_right t a).trans hat
  calc
    _ ≤ A*s^k + B*(A*s^k)^l := add_le_add ha
      (hbt.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)))
    _ = A*s^k + (B*A^l)*s^(k*l) := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
    _ ≤ A*s^(max k (k*l)) + (B*A^l)*s^(max k (k*l)) :=
      add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right _ _)))
    _ = _ := by rw [Nat.add_mul]

/-- Transfer any certified upstream directed reduction to the protocol
graph, with all actual witness translation and graph checks composed. -/
def toReduction : WitnessPreservingReduction C.model R where
  program := ()
  graphPolynomial := by
    obtain ⟨A,k,hs⟩ := C.statementBound
    obtain ⟨B,l,hg⟩ := reduction.graphPolynomial
    exact ⟨A+B*A^l,max k (k*l),fun n x => clock_compose (by omega) (hs n x)
      (hg n (C.statement n x))⟩
  witnessPolynomial := by
    obtain ⟨A,k,hs⟩ := C.witnessBound
    obtain ⟨B,l,hw⟩ := reduction.witnessPolynomial
    exact ⟨A+B*A^l,max k (k*l),fun n x w => clock_compose (by omega) (hs n x w)
      (hw n (C.statement n x) (C.witness n x w))⟩
  vertexBound := by
    obtain ⟨A,k,hs⟩ := C.statementBound
    obtain ⟨B,l,hv⟩ := reduction.vertexBound
    refine ⟨B*A^l,k*l,fun n x => ?_⟩
    have hs' : n+(C.statement n x).length+1 ≤ A*(n+x.length+1)^k :=
      (Nat.le_add_right _ _).trans (hs n x)
    change (reduction.target n (C.statement n x)).vertices ≤ _
    calc
      _ ≤ B*(n+(C.statement n x).length+1)^l := hv n (C.statement n x)
      _ ≤ B*(A*(n+x.length+1)^k)^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs' _)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
  enoughVertices := fun n x => reduction.enoughVertices n (C.statement n x)
  reflect := fun n x h => C.reflect n x (reduction.reflect n (C.statement n x) h)
  preserve := fun n x w h =>
    reduction.preserve n (C.statement n x) (C.witness n x w) (C.preserve n x w h)

end BinaryCompiler

end OwfCommit.DirectedHamiltonian
