import OwfCommit.Circuits.EffectBounds.Laws
import OwfCommit.Extraction.CHV.PaperEndpoint

/-!
# Accumulated error along a rewind branch

A one-sided error of at most `ε` per row gives at most `r * ε` over `r` rows, including a
branch that records before rewinding at a selected row. A shared random choice of strategy
adds no error.
-/
namespace OwfCommit.EffectBound

open ClassicalInteraction InteractiveHashing HeavyParentInstrument CHVIdealStrategy
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open private OwfCommit.CHVIdealStrategy.prepend from OwfCommit.Extraction.CHV.IdealStrategy

abbrev Nodes (Q : Type) (d : ℕ) := ∀ pos w q, Node Q d pos w q

variable {Q : Type} {d : ℕ} {A B : Nodes Q d} {ε : ℝ}

/-- Both choices at a reached row satisfy the same one-sided precision.
The returned control may depend on the entire path. -/
def NodesNear (A B : Nodes Q d) (ε : ℝ) : Prop :=
  ∀ pos w q,
    (∀ y, Near ((A pos w q).rewind y) ((B pos w q).rewind y) ε) ∧
    Near (A pos w q).recordThenRewind (B pos w q).recordThenRewind ε

theorem NodesNear.normal_near (h : NodesNear A B ε) (hε : 0 ≤ ε)
    (r k pos : ℕ) (y : Bits (k+r)) (q : Q) :
    Near (normal A r k pos y q) (normal B r k pos y q) (r * ε) := by
  induction r generalizing pos q with
  | zero =>
    rw [normal,normal]
    exact Near.refl _ (by positivity)
  | succ r ih =>
    rw [normal,normal,Nat.cast_succ,add_mul,one_mul, add_comm _ ε]
    apply Near.continueWith ((h pos (k+r) q).1 y)
    · rfl
    rintro (_ | ⟨row,b,next⟩)
    · exact Near.refl _ (by positivity)
    · exact (ih (pos+1) (Fin.tail y) next).map (fun z => (((row,b),z.1),z.2))

theorem NodesNear.switch_near (h : NodesNear A B ε) (hε : 0 ≤ ε)
    (r k pos : ℕ) (i : Fin r) (y : Bits (k+r)) (q : Q) :
    Near (switchAt A r k pos i y q) (switchAt B r k pos i y q) (r * ε) := by
  induction r generalizing pos q with
  | zero => exact i.elim0
  | succ r ih =>
    rw [switchAt,switchAt,Nat.cast_succ,add_mul,one_mul, add_comm _ ε]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cases_zero,Fin.cases_zero]
      apply Near.continueWith (h pos (k+r) q).2
      · rfl
      rintro (_ | ⟨row,b,next,z⟩)
      · exact Near.refl _ (by positivity)
      · exact (h.normal_near hε r k (pos+1) (Fin.tail z) next).map
          (fun u => (((row,b),u.1),u.2))
    | succ j =>
      rw [Fin.cases_succ,Fin.cases_succ]
      apply Near.continueWith ((h pos (k+r) q).1 y)
      · rfl
      rintro (_ | ⟨row,b,next⟩)
      · exact Near.refl _ (by positivity)
      · exact (ih (pos+1) j (Fin.tail y) next).map (fun z => (((row,b),z.1),z.2))

theorem NodesNear.branch_near (h : NodesNear A B ε) (hε : 0 ≤ ε)
    (r k pos : ℕ) (s : Fin (r+1)) (y : Bits (k+r)) (q : Q) :
    Near (branch A r k pos s y q) (branch B r k pos s y q) (r * ε) := by
  cases s using Fin.cases with
  | zero => exact h.normal_near hε r k pos y q
  | succ j => exact h.switch_near hε r k pos j y q

/-- A shared fair strategy index and all padding aborts cost no
additional error. -/
theorem near_choose {W : Type} {m : ℕ} {S T : Fin m → Program (Option W) d}
    (h : ∀ i, Near (S i) (T i) ε) (hε : 0 ≤ ε) :
    Near (CHVStrategyCoins.choose S) (CHVStrategyCoins.choose T) ε := by
  unfold CHVStrategyCoins.choose
  apply near_after
  intro p
  cases PendingSelection.decodePosition m p with
  | none => exact Near.refl _ hε
  | some i => exact h i

end
end OwfCommit.EffectBound
