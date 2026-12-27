import OwfCommit.Recording.HeavySources.PrefixWorkspace

/-! Finite padding of public context domains. All actually reached contexts remain available with their original coordinates. -/
namespace OwfCommit.ControllerBoundPadding

open ClassicalInteraction
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α M : Type}

/-- The transcript contribution counts unary framing and both messages in
each exchange. It is independent of the sender's memory representation. -/
def cost (t : Transcript) : ℕ :=
  t.length + (t.map fun e => 2 * e.1.length + 1 + (2 * e.2.length + 1)).sum + 1

def length (c : M) : ℕ :=
  if h : M = Message then (cast h c).length else 0

def sourceCost (x : Transcript × M) : ℕ := cost x.1 + length x.2
def maskCost (x : Transcript × Message × M) : ℕ := cost x.1 + x.2.1.length + length x.2.2

def limit (n : ℕ) (size : α → ℕ) (s : Finset α) : ℕ := max (2 ^ n) (s.sup size)

/-- The larger domain is used for physical workspace allocation only.
For an abstract control with infinite bounded fibres, keep the original
finite set. No decision procedure for running the sender is assumed. -/
def stock (n : ℕ) (size : α → ℕ) (s : Finset α) : Finset α :=
  if h : {x | size x ≤ limit n size s}.Finite then h.toFinset else s

def source (n : ℕ) (s : Finset (Transcript × M)) := stock n sourceCost s
def mask (n : ℕ) (s : Finset (Transcript × Message × M)) := stock n maskCost s

variable {n : ℕ} {size : α → ℕ} {s : Finset α} {x : α}

theorem mem_stock (h : x ∈ s) : x ∈ stock n size s := by
  unfold stock
  split
  · rw [Set.Finite.mem_toFinset]
    change size x ≤ max (2 ^ n) (s.sup size)
    exact (show size x ≤ s.sup size from Finset.le_sup h).trans (le_max_right _ _)
  · exact h

theorem stock_iff (finite : ∀ L, {y | size y ≤ L}.Finite) :
    x ∈ stock n size s ↔ size x ≤ limit n size s := by
  rw [stock,dite_eq_left (finite _),Set.Finite.mem_toFinset]
  rfl

theorem mem_source {q : Transcript × M} {u : Finset (Transcript × M)}
    (h : q ∈ u) : q ∈ source n u := mem_stock h

theorem mem_mask {q : Transcript × Message × M} {u : Finset (Transcript × Message × M)}
    (h : q ∈ u) : q ∈ mask n u := mem_stock h

@[simp] theorem message (c : Message) : length c = c.length := by
  simp [length]

end

end OwfCommit.ControllerBoundPadding
