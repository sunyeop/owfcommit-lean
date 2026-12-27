import OwfCommit.Circuits.Printing.Copy

/-!
# Preservation of the statement experiment on the full support

The indexed outcomes agree on the probability, statement and private
density with its probability included. All other physical outcomes have
zero mass. Both the forward and backward implications for false-only
generation use these support facts, without dividing by a probability.
-/
namespace OwfCommit.PrintedCircuit.Static.Copy

open ArgumentReduction RelationExecution
open ClassicalInteraction Matrix
open CircuitFreshSource (Source)
open FreshAncilla (action)
open SharedOpening (blankState)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000
set_option maxRecDepth 3100

namespace Matches

variable {B : Source} {C : Copy B} (h : C.Matches)
  (n : ℕ) (i : B.Outcome n)

include h

theorem initial :
    C.origin.density n (C.index n i) =
      ∑ j, (B.measure n).instrument.kraus i j * (blankState 0).density *
        ((B.measure n).instrument.kraus i j)ᴴ := by
  change (C.row n (C.index n i) * (blankState (0 : Fin (2^B.data n))).density *
    (C.row n (C.index n i))ᴴ : Operator (2^B.data n)) = _
  rw [h.on]
  simp only [Source.measure,action,Finset.univ_unique,Finset.sum_singleton]

theorem weight : C.origin.mass n (C.index n i) = B.law n i := by
  rw [Origin.mass,h.initial,Source.law,SourceStopExecution.Quantum.law_apply]

theorem retained :
    C.origin.density n (C.index n i) = (B.law n i).toReal • (B.posterior n i).density := by
  rw [h.initial,Source.law,Source.posterior,SourceStopExecution.Quantum.posterior_weight]

theorem zero (b : C.origin.Outcome n) (bad : b ∉ Set.range (C.index n)) :
    C.origin.mass n b = 0 := by
  have empty : C.origin.density n b = 0 := by
    change (C.row n b * (blankState (0 : Fin (2^B.data n))).density * (C.row n b)ᴴ :
      Operator (2^B.data n)) = (0 : Operator (2^B.data n))
    rw [h.off n b bad,zero_mul,zero_mul]
  simp [Origin.mass,empty]

theorem support (b : C.origin.Outcome n) :
    C.origin.mass n b ≠ 0 ↔ ∃ i ∈ (B.law n).support, C.index n i = b := by
  constructor
  · intro nz
    have present : b ∈ Set.range (C.index n) := by
      by_contra bad
      exact nz (h.zero n b bad)
    obtain ⟨j,rfl⟩ := present
    rw [h.weight] at nz
    exact ⟨j,nz,rfl⟩
  · rintro ⟨j,u,rfl⟩
    rw [h.weight]
    exact u

theorem false_iff (R : Relation) : B.FalseOnly R ↔ C.origin.FalseOnly R := by
  constructor
  · intro f n b u
    obtain ⟨j,g,rfl⟩ := (h.support n b).mp u
    rw [h.label]
    exact f n j g
  · intro f n j g
    rw [← h.label n j]
    exact f n (C.index n j) ((h.support _ _).mpr ⟨j,g,rfl⟩)

end Matches

theorem faithful (B : Source) :
    ∃ C : Copy B, C.Matches ∧
      (∀ n i, C.origin.mass n (C.index n i) = B.law n i ∧
        C.origin.density n (C.index n i) = (B.law n i).toReal • (B.posterior n i).density) ∧
      (∀ n b, C.origin.mass n b ≠ 0 ↔ ∃ i ∈ (B.law n).support, C.index n i = b) ∧
      (∀ R, B.FalseOnly R ↔ C.origin.FalseOnly R) := by
  obtain ⟨C,h⟩ := compile B
  exact ⟨C,h,fun n i => ⟨h.weight n i,h.retained n i⟩,h.support,h.false_iff⟩

end
end OwfCommit.PrintedCircuit.Static.Copy
