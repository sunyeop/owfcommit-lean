import OwfCommit.Arguments.Verification.NetBase

/-! Expand a finite Boolean rule by successively fixing each input bit.
All gate kinds share the same decision tree. Only the constants at its
leaves depend on the kind, so the output index is common to all kinds. -/
namespace OwfCommit.VerifierNetwork
namespace Template

variable {κ ρ : Type}

private structure Cell (ρ : Type) where
  nand : Bool
  bit : Bool
  left : Source ρ
  right : Source ρ

private def node (l r : Source ρ) : Cell ρ := ⟨true, false, l, r⟩

private def allowed (i : ℕ) (g : Cell ρ) : Prop :=
  g.nand = true → prior i g.left ∧ prior i g.right

private def value (s : ρ → Bool) (a : ℕ → Bool) (g : Cell ρ) : Bool :=
  if g.nand then !(read s a g.left && read s a g.right) else g.bit

/-- A block may start at any offset. Its specification makes no
assumption on the contents of wires below that offset. -/
private def Builds (f : Rule κ ρ) : Prop :=
  ∀ start : ℕ, ∃ stop : ℕ, start ≤ stop ∧ ∃ code : κ → ℕ → Cell ρ,
    (∀ k i, start ≤ i → i ≤ stop → allowed i (code k i)) ∧
    (∀ k s (a : ℕ → Bool),
      (∀ i, start ≤ i → i ≤ stop → a i = value s a (code k i)) →
      a stop = f k s)

private theorem constant (bit : κ → Bool) :
    Builds (ρ := ρ) (fun k _ => bit k) := by
  intro start
  refine ⟨start, le_rfl, fun k _ => ⟨false, bit k, .inr 0, .inr 0⟩, ?_, ?_⟩
  · intro k i _ _
    simp [allowed]
  · intro k s a h
    exact h start le_rfl le_rfl

private theorem input (p : ρ) : Builds (κ := κ) (fun _ s => s p) := by
  intro start
  refine ⟨start + 1, Nat.le_succ _, fun _ i =>
    if i = start then node (.inl p) (.inl p) else node (.inr start) (.inr start), ?_, ?_⟩
  · intro k i hi _
    by_cases e : i = start
    · simp [e, allowed, node, prior]
    · simp [e, allowed, node, prior, show start < i by omega]
  · intro k s a h
    have h₀ : a start = !(s p) := by
      simpa [value, node, read] using h start le_rfl (Nat.le_succ _)
    simpa [value, node, read, h₀] using h (start + 1) (Nat.le_succ _) le_rfl

private def negAnd (f g : Rule κ ρ) : Rule κ ρ :=
  fun k s => !(f k s && g k s)

private theorem combine {f g : Rule κ ρ} (hf : Builds f) (hg : Builds g) :
    Builds (negAnd f g) := by
  intro start
  obtain ⟨m, hm, A, leftOk, leftEval⟩ := hf start
  obtain ⟨n, hn, B, rightOk, rightEval⟩ := hg (m+1)
  refine ⟨n+1, by omega, fun k i =>
    if i ≤ m then A k i else if i ≤ n then B k i else node (.inr m) (.inr n), ?_, ?_⟩
  · intro k i lo hi
    by_cases a : i ≤ m
    · simpa only [ite_eq_left a] using leftOk k i lo a
    by_cases b : i ≤ n
    · simpa only [ite_eq_right a, ite_eq_left b] using rightOk k i (by omega) b
    simp [a, b, allowed, node, prior, show m < i by omega, show n < i by omega]
  · intro k s a h
    have left : a m = f k s := by
      apply leftEval
      intro i lo hi
      simpa only [ite_eq_left hi] using h i lo (by omega)
    have right : a n = g k s := by
      apply rightEval
      intro i lo hi
      simpa only [ite_eq_right (show ¬i ≤ m by omega), ite_eq_left hi] using h i (by omega) (by omega)
    simpa [show ¬ n+1 ≤ m by omega, value, node, read, left, right, negAnd] using
      h (n+1) (by omega) le_rfl

private def Uses (P : Finset ρ) (f : Rule κ ρ) : Prop :=
  ∀ k s t, (∀ p ∈ P, s p = t p) → f k s = f k t

private theorem expand (P : Finset ρ) :
    ∀ f : Rule κ ρ, Uses P f → Builds f := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro f h
    have eq : f = fun k _ => f k (fun _ => false) := by
      funext k s
      exact h k s _ (by simp)
    rw [eq]
    exact constant _
  | @insert p P _ ih =>
    intro f h
    let bit : Rule κ ρ := fun _ s => s p
    let branch (b : Bool) : Rule κ ρ :=
      fun k s => f k (fun i => if i = p then b else s i)
    have branches (b) : Builds (branch b) := by
      apply ih
      intro k s t eq
      apply h
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · rw [eq i hi]
    have select : f = negAnd (negAnd bit (branch true)) (negAnd (negAnd bit bit) (branch false)) := by
      funext k s
      have same : branch (s p) k s = f k s := by
        unfold branch
        apply congrArg (f k)
        funext i
        split
        · subst i
          rfl
        · rfl
      cases e : s p <;> simp [negAnd, bit, e] at same ⊢ <;> exact same.symm
    rw [select]
    have test : Builds bit := input p
    exact combine (combine test (branches true)) (combine (combine test test) (branches false))

end Template

open Template

/-- Every rule on finitely many input ports has a shared NAND template.
The construction also handles the empty port set using a single constant. -/
theorem template {κ ρ : Type} [Fintype κ] [Fintype ρ] (f : Rule κ ρ) :
    Nonempty (Template f) := by
  have all : Uses Finset.univ f := by
    intro k s t eq
    exact congrArg (f k) (funext fun p => eq p (Finset.mem_univ _))
  obtain ⟨stop, _, code, earlier, valid⟩ := expand Finset.univ f all 0
  exact ⟨{
    last := stop
    nand := fun k i => (code k i).nand
    bit := fun k i => (code k i).bit
    left := fun k i => (code k i).left
    right := fun k i => (code k i).right
    earlier := fun k i hi => earlier k i (Nat.zero_le _) hi
    valid := fun k s a h => valid k s a (fun i _ hi => h i hi)
  }⟩

end OwfCommit.VerifierNetwork
