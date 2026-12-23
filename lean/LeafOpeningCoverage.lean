import RecordingCoverage

/-! Transfer coverage at the leaves to the openings of a stopped root trial
    (Theorem 7, "What the source records cover"). All masses below use the
    same finite path weights, including any loss of mass due to aborts. -/

namespace OwfCommit.RecordingCoverage

inductive ThresholdTree (ι : Type*) where
  | leaf (i : ι)
  | node (arity allowedOutside : ℕ) (child : Fin arity → ThresholdTree ι)

/-- At a parent at most the public threshold of its children may fail. -/
noncomputable def ThresholdTree.covers {ι : Type*} (tree : ThresholdTree ι)
    (marked : Finset ι) : Prop := by
  classical
  exact match tree with
    | .leaf i => i ∈ marked
    | .node m v child =>
      m ≤ (Finset.univ.filter fun i => (child i).covers marked).card + v

theorem ThresholdTree.covers_mono {ι : Type*} (tree : ThresholdTree ι)
    {a b : Finset ι} (hab : a ⊆ b) : tree.covers a → tree.covers b := by
  classical
  induction tree with
  | leaf i =>
    simpa only [covers] using (fun hi : i ∈ a => hab hi)
  | node m v child ih =>
    intro h
    simp only [covers] at h ⊢
    apply h.trans
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu, ha⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, ih i ha⟩

/-- A disclosed first-phase tree. At an internal node the relation checks an
    opening against a tuple of child values and the transcript of that node.
    At the root it can include the public mask. -/
inductive OpenedTree (ι α : Type*) where
  | leaf (site : ι) (value : α) (candidates : Finset α)
  | node (arity allowedOutside : ℕ) (value : α)
      (acceptsTuple : (Fin arity → α) → α → Prop) (child : Fin arity → OpenedTree ι α)

namespace OpenedTree

variable {ι α : Type*}

def value : OpenedTree ι α → α
  | .leaf _ z _ | .node _ _ z _ _ => z

def shape : OpenedTree ι α → ThresholdTree ι
  | .leaf i _ _ => .leaf i
  | .node m v _ _ child => .node m v (fun i => (child i).shape)

def valid : OpenedTree ι α → Prop
  | .leaf .. => True
  | .node _ _ z acceptsTuple child => acceptsTuple (fun i => (child i).value) z ∧ ∀ i, (child i).valid

def marked (sites : Finset ι) : OpenedTree ι α → Prop
  | .leaf i z candidates => i ∈ sites → z ∈ candidates
  | .node _ _ _ _ child => ∀ i, (child i).marked sites

/-- The candidate values propagated from the leaf lists through the transcript. -/
noncomputable def allows (t : OpenedTree ι α) (a : α) : Prop := by
  classical
  exact match t with
    | .leaf _ _ candidates => a ∈ candidates
    | .node m v _ acceptsTuple child => ∃ tuple, acceptsTuple tuple a ∧
        m ≤ (Finset.univ.filter fun i => (child i).allows (tuple i)).card + v

theorem allows_value {sites : Finset ι} (t : OpenedTree ι α) (hv : t.valid)
    (hm : t.marked sites) (hc : t.shape.covers sites) : t.allows t.value := by
  classical
  induction t with
  | leaf i z candidates =>
    exact hm (by simpa only [shape, ThresholdTree.covers] using hc)
  | node m v z acceptsTuple child ih =>
    obtain ⟨hmatch, hchildren⟩ := hv
    simp only [value, allows]
    refine ⟨fun i => (child i).value, hmatch, ?_⟩
    simp only [shape, ThresholdTree.covers] at hc
    apply hc.trans
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu, hcov⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, ih i (hchildren i) (hm i) hcov⟩

end OpenedTree

variable {Ω : Type*} [Fintype Ω] {W : ℕ}

/-- Bound a stopped event by the sum of the masses of finitely many events
    that cover it. The events can overlap, and the path weights need not sum to one. -/
theorem uniformStopMass_le_sum {ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (event : Ω → Fin W → Prop) (pieces : ι → Ω → Fin W → Prop)
    (cover : ∀ ω, 0 < p ω → ∀ j, event ω j → ∃ i, pieces i ω j) :
    uniformStopMass p event ≤ ∑ i, uniformStopMass p (pieces i) := by
  classical
  unfold uniformStopMass
  rw [← Finset.sum_div, Finset.sum_comm (s := Finset.univ (α := ι))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg W)
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  rcases (hp ω).eq_or_lt with hzero | hpos
  · simp [← hzero]
  by_cases h : event ω j
  · obtain ⟨i, hi⟩ := cover ω hpos j h
    simp only [h, ↓reduceIte]
    have hle := Finset.single_le_sum (f := fun i => if pieces i ω j then p ω else 0)
      (fun i _ => by split_ifs <;> positivity [hp ω]) (Finset.mem_univ i)
    simpa only [hi, ↓reduceIte] using hle
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity [hp ω]

/-- Local data from an accepted raw trial. Heavy values and the leaf
    candidates may be classified solely in the analysis. The second-phase
    estimate bounds insufficient heavy leaves. The remaining comparison
    identifies heavy misses in the live root with the source experiment. -/
structure LeafOpeningCover {α : Type*} (sites : ℕ) (weight : Ω → ℝ) (candidates : Ω → Finset α)
    (trial : Ω → Fin W → Option α) (leafMiss finiteErr : ℝ) where
  tree : Ω → ThresholdTree (Fin sites)
  heavy : Ω → Fin W → Finset (Fin sites)
  listed : Ω → Fin W → Finset (Fin sites)
  /-- The successful trial supplies local opening equations, the actual leaf
      indices, and the transcript's recursively defined root candidate set. -/
  acceptedOpening : ∀ ω, 0 < weight ω → ∀ j a, trial ω j = some a → ∃ t : OpenedTree (Fin sites) α,
    t.value = a ∧ t.shape = tree ω ∧ t.valid ∧ t.marked (listed ω j) ∧
    ∀ z, t.allows z ↔ z ∈ candidates ω
  insufficient : uniformStopMass weight
    (fun ω j => trial ω j ≠ none ∧ ¬ (tree ω).covers (heavy ω j)) ≤ finiteErr
  sourceMarginals : (∑ c : Fin sites, uniformStopMass weight (fun ω j =>
    trial ω j ≠ none ∧ c ∈ heavy ω j ∧ c ∉ listed ω j)) ≤ leafMiss

theorem LeafOpeningCover.compatible {α : Type*} {sites : ℕ} {weight : Ω → ℝ}
    {candidates : Ω → Finset α} {trial : Ω → Fin W → Option α} {leafMiss finiteErr : ℝ}
    (B : LeafOpeningCover sites weight candidates trial leafMiss finiteErr)
    (ω : Ω) (hω : 0 < weight ω) (j : Fin W) (a : α) (ha : trial ω j = some a)
    (hc : (B.tree ω).covers (B.listed ω j)) : a ∈ candidates ω := by
  obtain ⟨t, rfl, heq, hv, hm, hS⟩ := B.acceptedOpening ω hω j a ha
  exact (hS _).mp (t.allows_value hv hm (heq ▸ hc))

theorem LeafOpeningCover.outside_le {α : Type*} {sites : ℕ} {weight : Ω → ℝ}
    {candidates : Ω → Finset α} {trial : Ω → Fin W → Option α} {leafMiss finiteErr : ℝ}
    (B : LeafOpeningCover sites weight candidates trial leafMiss finiteErr)
    (hp : ∀ ω, 0 ≤ weight ω) :
    uniformStopMass weight (fun ω => Outside (candidates ω) (trial ω)) ≤
      leafMiss + finiteErr := by
  classical
  let pieces : Option (Fin sites) → Ω → Fin W → Prop
    | none, ω, j => trial ω j ≠ none ∧ ¬ (B.tree ω).covers (B.heavy ω j)
    | some c, ω, j => trial ω j ≠ none ∧ c ∈ B.heavy ω j ∧ c ∉ B.listed ω j
  have cover : ∀ ω, 0 < weight ω → ∀ j, Outside (candidates ω) (trial ω) j → ∃ i, pieces i ω j := by
    rintro ω hω j ⟨a, ha, hnot⟩
    have hacc : trial ω j ≠ none := by simp [ha]
    by_cases h : (B.tree ω).covers (B.heavy ω j)
    · have hsub : ¬ B.heavy ω j ⊆ B.listed ω j :=
        fun hs => hnot (B.compatible ω hω j a ha ((B.tree ω).covers_mono hs h))
      obtain ⟨c, hH, hL⟩ := Finset.not_subset.mp hsub
      exact ⟨some c, hacc, hH, hL⟩
    · exact ⟨none, hacc, h⟩
  refine (uniformStopMass_le_sum weight hp _ pieces cover).trans ?_
  rw [Fintype.sum_option]
  exact (add_le_add B.insufficient B.sourceMarginals).trans_eq (add_comm _ _)

end OwfCommit.RecordingCoverage
