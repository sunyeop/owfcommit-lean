import OwfCommit.Extraction.SuccessBound.Double

/-! One common vector space for all ordered pairs and prefixes.
The same path-dependent terminal test is applied to every summand of
the noncommutative decomposition. -/
namespace OwfCommit.ExtractionBoundVector

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundPaths ExtractionBoundMass ExtractionBoundSums ExtractionBoundNorms
open ExtractionBoundScale
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

abbrev Paths (r k : ℕ) := PublicTranscript r k × Bits k × Bits k

variable {r k d q t : ℕ}

def along {A : Type} (f : Family r k A) (ω : Paths r k) := f ω.1 ω.2.1 ω.2.2

theorem sum_paths (f : Paths r k → ℝ) :
    ∑ ω, f ω = total (fun τ u v => f (τ,u,v)) := by
  simp only [total,Fintype.sum_prod_type]

theorem observe_paths (E : Family r k (Operator d)) (ρ : Operator d)
    (hE : ∀ τ u v, (E τ u v).PosSemidef) (hρ : ρ.PosSemidef) (A : Paths r k → Operator d) :
    ‖observe (along E) ρ A‖ ^ 2 =
      total fun τ u v => score (E τ u v) (push (A (τ,u,v)) ρ) := by
  rw [observe_squared (along E) ρ (fun ω => hE ω.1 ω.2.1 ω.2.2) hρ, sum_paths]
  rfl

variable (S : Sender d) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (H : Transcript)
  (E : Family r k (Operator d)) (ρ : Operator d)

theorem path_triangle {h : ℝ} {p : Fin (r+1) → ℝ}
    (hE : ∀ τ u v, (E τ u v).PosSemidef) (hρ : ρ.PosSemidef)
    (honest : total (fun τ u v => score (E τ u v) (push (honestPath S η H τ) ρ)) =
      (zeta q ^ r)^2 * h)
    (normal : total (fun τ u v => score (E τ u v) (push (normalPath S η hp hu H τ v) ρ)) ≤
      2^q * p 0)
    (single : ∀ j : Fin r, total (fun τ u v =>
      score (E τ u v) (push (singlePath S η hp hu H τ u v j.val) ρ)) ≤
      2^(q+1) * p j.succ)
    (double : ∀ j : Fin r, ∀ i < j.val, total (fun τ u v =>
      score (E τ u v) (push (doublePath S η hp hu H τ u v i j.val) ρ)) ≤
      4 * (zeta q ^ i)^2 * (1/2^t)) :
    Triangle q t h p := by
  let L (i : ℕ) (ω : Paths r k) := actual S η H ω.1 i
  let U (i : ℕ) (ω : Paths r k) := target S η hp hu H ω.1 ω.2.1 i
  let V (i : ℕ) (ω : Paths r k) := target S η hp hu H ω.1 ω.2.2 i
  let Eu (i : ℕ) (ω : Paths r k) := error S η hp hu H ω.1 ω.2.1 i
  let Ev (i : ℕ) (ω : Paths r k) := error S η hp hu H ω.1 ω.2.2 i
  refine triangle_of_branch_norms (observe (along E) ρ) L U V Eu Ev
    (fun i hi => funext fun ω => ExtractionBoundPaths.factor S η hp hu H ω.1 ω.2.1 i hi)
    (fun i hi => funext fun ω => ExtractionBoundPaths.factor S η hp hu H ω.1 ω.2.2 i hi)
    ?_ ?_ ?_ ?_
  · rw [observe_paths E ρ hE hρ]
    simp only [segment_eval]
    exact honest
  · rw [observe_paths E ρ hE hρ]
    simp only [segment_eval]
    exact normal
  · intro j
    rw [observe_paths E ρ hE hρ]
    simp only [Pi.mul_apply, segment_eval]
    exact single j
  · intro j hj i hi
    rw [observe_paths E ρ hE hρ]
    simp only [Pi.mul_apply, segment_eval]
    exact double ⟨j,hj⟩ i hi

end
end OwfCommit.ExtractionBoundVector
