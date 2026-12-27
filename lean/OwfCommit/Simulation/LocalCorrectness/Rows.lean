import OwfCommit.Simulation.LocalCorrectness.Overlap
import OwfCommit.Circuits.AdaptiveControl.AdaptivePathLayout

/-! The ideal image has one occupied block per history. To test the
physical word we only read the corresponding blocks of that word. -/
namespace OwfCommit.LocalSimulation
open ClassicalInteraction Matrix RewindCircuit AdaptivePath MatchedKrausError
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d w : ℕ} {ι : Type} [Fintype ι]
  (addr : ι ↪ Fin w) (K : ι → Operator d) (B : Rect d (d*w))

theorem slot_columns (L : Fin w → Operator d) (s : Fin w) :
    slot (columns L) s = L s := by
  ext i j : 1
  simp [slot,columns]

theorem occupied_overlap :
    (columns (Tree.padded addr K))ᴴ * B = ∑ p, (K p)ᴴ * slot B (addr p) := by
  rw [overlap_slots]
  simp_rw [slot_columns]
  symm
  apply Finset.sum_of_injOn addr addr.injective.injOn
  · intro _ _
    exact Finset.mem_univ _
  · intro s _ missing
    have outside : ¬∃ p, addr p = s := by
      rintro ⟨p,rfl⟩
      exact missing ⟨p,Finset.mem_univ _,rfl⟩
    simp [Tree.padded,outside]
  · intro p _
    rw [Tree.padded_at]

theorem occupied_gram :
    (columns (Tree.padded addr K))ᴴ * columns (Tree.padded addr K) = ∑ p, (K p)ᴴ * K p := by
  rw [occupied_overlap]
  simp_rw [slot_columns,Tree.padded_at]

/-- The bound has no factor for the dimension of the discarded register.
In particular there is no assumption about the rows outside the image of addr. -/
theorem occupied_bound (complete : ∑ p, (K p)ᴴ * K p = 1) (iso : Bᴴ * B = 1)
    {ε : ℝ} (pos : 0 ≤ ε)
    (close : ‖1 - ∑ p, (K p)ᴴ * slot B (addr p)‖ ≤ ε^2/2) :
    ‖columns (Tree.padded addr K) - B‖ ≤ ε := by
  apply overlap_bound _ _ ((occupied_gram addr K).trans complete) iso pos
  rwa [occupied_overlap]

theorem occupied_exact (complete : ∑ p, (K p)ᴴ * K p = 1) (iso : Bᴴ * B = 1)
    (exactRows : ∀ p, slot B (addr p) = K p) :
    columns (Tree.padded addr K) = B := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply occupied_bound addr K B complete iso le_rfl
  simp only [exactRows,complete,sub_self,norm_zero]
  norm_num

end
end OwfCommit.LocalSimulation
