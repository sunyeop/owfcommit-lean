import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

/-!
# Reflection between valid openings of opposite bits

The distinguishing gap comes from interference between the two valid bit subspaces. Four
times the squared gap is at most the product of the mass of valid openings and the transition
mass under reflection, with both branches left unnormalized.
-/
namespace OwfCommit

open scoped InnerProductSpace

abbrev OpeningSpace (dim : ℕ) := EuclideanSpace ℂ (Fin dim)

/-- A purified valid state after dilation of the final test. Each vector
    retains its original Born weight. The two valid bit spaces are orthogonal. -/
structure ReflectedHistory where
  dim : ℕ
  accept : Submodule ℂ (OpeningSpace dim)
  valid : Bool → Submodule ℂ (OpeningSpace dim)
  disjointBits : valid true ≤ (valid false)ᗮ
  state : Bool → OpeningSpace dim
  validState : ∀ b, state b ∈ valid b

namespace ReflectedHistory

noncomputable section

def gap (h : ReflectedHistory) : ℝ :=
  let E := h.accept.starProjection
  ‖E (h.state false + h.state true)‖ ^ 2 -
    (‖E (h.state false)‖ ^ 2 + ‖E (h.state true)‖ ^ 2)

def alpha (h : ReflectedHistory) : ℝ := ‖h.state false‖ ^ 2 + ‖h.state true‖ ^ 2

/-- The reflection used by the distinguisher is I − 2E. -/
def opposite (h : ReflectedHistory) (b : Bool) : OpeningSpace h.dim :=
  (h.valid (!b)).starProjection (-(h.accept.reflection (h.state b)))

def transition (h : ReflectedHistory) : ℝ :=
  ‖h.opposite false‖ ^ 2 + ‖h.opposite true‖ ^ 2

theorem alpha_nonneg (h : ReflectedHistory) : 0 ≤ h.alpha := by unfold alpha; positivity
theorem transition_nonneg (h : ReflectedHistory) : 0 ≤ h.transition := by unfold transition; positivity

private theorem state_orthogonal (h : ReflectedHistory) (b : Bool) :
    ⟪h.state (!b), h.state b⟫_ℂ = 0 := by
  have hft := (Submodule.mem_orthogonal _ _).mp
    (h.disjointBits (h.validState true)) _ (h.validState false)
  cases b
  · exact inner_eq_zero_symm.mp hft
  · exact hft

private theorem gap_eq (h : ReflectedHistory) (b : Bool) :
    h.gap = 2 * (⟪h.state (!b), h.accept.starProjection (h.state b)⟫_ℂ).re := by
  dsimp only [gap]
  rw [map_add, norm_add_sq (𝕜 := ℂ)]
  have hp (x : OpeningSpace h.dim) :
      h.accept.starProjection (h.accept.starProjection x) = h.accept.starProjection x :=
    h.accept.starProjection_eq_self_iff.mpr (h.accept.starProjection_apply_mem x)
  cases b
  · rw [inner_re_symm (𝕜 := ℂ) (h.accept.starProjection _) (h.accept.starProjection _),
      h.accept.inner_starProjection_left_eq_right, hp]
    simp only [Bool.not_false]
    dsimp
    ring
  · rw [h.accept.inner_starProjection_left_eq_right, hp]
    simp only [Bool.not_true]
    dsimp
    ring

private theorem direction (h : ReflectedHistory) (b : Bool) :
    |h.gap| ≤ ‖h.state (!b)‖ * ‖h.opposite b‖ := by
  have proj : ⟪h.state (!b), h.opposite b⟫_ℂ =
      ⟪h.state (!b), -(h.accept.reflection (h.state b))⟫_ℂ := by
    rw [opposite, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (h.validState (!b))]
  have hv : (⟪h.state (!b), h.opposite b⟫_ℂ).re = -h.gap := by
    rw [proj, h.gap_eq b, Submodule.reflection_apply, inner_neg_right, inner_sub_right,
      two_smul, inner_add_right, h.state_orthogonal b]
    simp
    ring
  calc
    |h.gap| = |(⟪h.state (!b), h.opposite b⟫_ℂ).re| := by rw [hv, abs_neg]
    _ ≤ _ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem bound (h : ReflectedHistory) : 2 * |h.gap| ≤ Real.sqrt (h.alpha * h.transition) := by
  have hm := add_le_add (h.direction false) (h.direction true)
  simp only [Bool.not_false, Bool.not_true, ← two_mul] at hm
  refine hm.trans ((Real.le_sqrt (by positivity) (mul_nonneg h.alpha_nonneg h.transition_nonneg)).mpr ?_)
  unfold alpha transition
  nlinarith only [sq_nonneg (‖h.state false‖ * ‖h.opposite false‖ -
    ‖h.state true‖ * ‖h.opposite true‖)]

theorem transition_le_alpha (h : ReflectedHistory) : h.transition ≤ h.alpha := by
  have hc (b : Bool) : ‖h.opposite b‖ ≤ ‖h.state b‖ := by
    simpa only [opposite, norm_neg, LinearIsometryEquiv.norm_map] using
      (h.valid (!b)).norm_starProjection_apply_le (-(h.accept.reflection (h.state b)))
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hc false) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hc true) 2)

theorem abs_gap_le (h : ReflectedHistory) : |h.gap| ≤ h.alpha / 2 := by
  have ht := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.transition_le_alpha h.alpha_nonneg)
  rw [← sq, Real.sqrt_sq h.alpha_nonneg] at ht
  linarith only [h.bound, ht]

end
end ReflectedHistory
end OwfCommit
