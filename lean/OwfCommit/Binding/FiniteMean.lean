import OwfCommit.Recording.Coverage.MarkedMass
import OwfCommit.Binding.CausalIH

/-! The real-valued sum over reached branches and the PMF expectation
of the same finite score. -/
namespace OwfCommit.FiniteMean

open scoped ENNReal
noncomputable section

theorem ofReal_mean {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (score : X → ℝ≥0∞)
    (finite : ∀ x, score x ≠ ⊤) :
    ENNReal.ofReal (MarkedMass.mean μ e (fun x => (score x).toReal)) =
      CausalIH.expect μ score := by
  let g (x : X) : ℝ≥0∞ := μ x * score x
  have hs : Function.support g ⊆ μ.support := by
    intro x hx
    apply (PMF.mem_support_iff _ _).mpr
    intro hz
    exact hx (by simp [g,hz])
  unfold MarkedMass.mean ProverResponseLaw.prefixWeight CausalIH.expect
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  change _ = ∑' x, g x
  rw [← tsum_subtype_eq_of_support_subset hs, ← e.tsum_eq (fun x => g x.val), tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  simp [g,ENNReal.ofReal_mul ENNReal.toReal_nonneg,μ.apply_ne_top,finite]

theorem ofReal_mean_nat {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (score : X → ℕ) :
    ENNReal.ofReal (MarkedMass.mean μ e (fun x => (score x : ℝ))) =
      CausalIH.expect μ (fun x => (score x : ℝ≥0∞)) := by
  simpa using ofReal_mean μ e (fun x => (score x : ℝ≥0∞)) (by simp)

end
end OwfCommit.FiniteMean
