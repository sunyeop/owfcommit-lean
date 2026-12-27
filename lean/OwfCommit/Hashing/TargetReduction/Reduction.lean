import OwfCommit.Hashing.TargetReduction.Compare
import OwfCommit.Hashing.TargetReduction.Scale
import OwfCommit.Hashing.TargetReduction.Family

/-! An infinitely often lower bound on the uniform-target game gives an infinitely often inversion bound for one fixed, metered, length-preserving program. Only the implementation of the response kernel is a parameter. -/
namespace OwfCommit.TargetReduction

open Filter TargetReductionTape
open TargetReductionPacket (family selector cost)
open TargetReductionExperiment (bound game)
open TargetReductionCompare (Response Close comparison)
open TargetReductionScale (real_lower small)
open LengthPreservingHashEndpoint (Instance)
open LengthPreservingHashGame (success)
open FairTapeMachine (Code)
open UniformInverter (backend)
open PendingSelection (padded)
open PublicModelAsymptotic (inverse_pos)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance) (A : ∀ n, Response L n)

def probability (n : ℕ) : ℝ≥0∞ := game (family (L.g n) n) (A n) true

def Ready : Prop := ∀ j : ℕ, ∃ P : Code backend (query L),
    ∀ᶠ n in atTop, Close L P n (A n) (inversePower n j)

theorem quantitative (ok : Ready L A) (j : ℕ) :
    ∃ Q : Code backend L.v, ∀ᶠ n in atTop, (probability L A n).toReal ≤
      cost (L.v n) n + (padded (positions L n) : ℝ) *
        ((success L.g Q n).toReal + inversePower n j) := by
  obtain ⟨P,hp⟩ := ok j
  obtain ⟨Q,hq⟩ := comparison L P
  refine ⟨Q,?_⟩
  filter_upwards [hp,TargetReductionThin.eventually L] with n h thin
  have b := bound (family (L.g n) n) (L.g n) (selector (L.v n) n) (A n)
    (TargetReductionFamily.secure (L.g n) thin n)
  exact b.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hq n (A n) _ h (inverse_pos n j).le) (by positivity)))

theorem reduce (ok : Ready L A) (k : ℕ)
    (freq : ∃ᶠ (n : ℕ) in atTop, (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ k ≤ probability L A n) :
    ∃ (Q : Code backend L.v) (j : ℕ), ∃ᶠ (n : ℕ) in atTop,
      (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ success L.g Q n := by
  obtain ⟨j,hj⟩ := small L k
  obtain ⟨Q,hq⟩ := quantitative L A ok j
  refine ⟨Q,j,(freq.and_eventually (hj.and hq)).mono ?_⟩
  rintro n ⟨low,h,b⟩
  have game_finite : probability L A n ≠ ⊤ := PMF.apply_ne_top _ _
  have success_finite : success L.g Q n ≠ ⊤ := PMF.apply_ne_top _ _
  have a := ((real_lower game_finite n k).mp low).trans b
  apply (real_lower success_finite n j).mpr
  exact le_of_not_gt fun lt => (not_lt_of_ge a) (h _ lt.le)

end
end OwfCommit.TargetReduction
