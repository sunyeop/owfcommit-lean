import RecordingCoverage
import Mathlib.Tactic.Linarith

/-!
# Disturbance from recording the first-phase strings

The grouped measurement keeps every candidate string and failure separate.
After an outside outcome its continuation score can differ from that of
the actual measurement by at most one. Sum this difference over the full
virtual trial paths, with the actual history frozen after the stopping slot.
-/

namespace OwfCommit

open RecordingCoverage

noncomputable section

variable {Ω α : Type*} [Fintype Ω] {W : ℕ}

/-- Only the first W−1 trial slots can run a full cycle. -/
def rootCycleSlot (j : Fin (W-1)) : Fin W := j.castLE (Nat.sub_le W 1)

/-- Scores are expectations of the original continuation. A grouped score
    on the outside outcome may be represented by its conditional mean on the
    entire group. No joint sampling of both postmeasurement quantum states
    is needed. All costs use the original path weights, including aborts. -/
structure RootRepairAt (weight : Ω → ℝ) (candidates : Ω → Finset α)
    (trial : Ω → Fin W → Option α) (s loss repairCost : ℝ) where
  stop : Ω → Fin W
  score : Ω → ℕ → ℝ
  grouped : Ω → Fin (W-1) → ℝ
  score_nonneg : ∀ ω j, 0 ≤ score ω j
  grouped_le_one : ∀ ω j, grouped ω j ≤ 1
  frozen : ∀ ω j, stop ω ≤ rootCycleSlot j → score ω j.val = score ω (j.val+1)
  sameRepair : ∀ ω j, rootCycleSlot j < stop ω →
    ¬ Outside (candidates ω) (trial ω) (rootCycleSlot j) →
    grouped ω j = score ω (j.val+1)
  cycleCost : ℝ
  /-- Local CMSZ bound on the grouped repair, restricted to active histories. -/
  groupedCycle : ∀ j, (∑ ω, if rootCycleSlot j < stop ω
    then weight ω * (score ω j.val - grouped ω j) else 0) ≤ cycleCost
  sourceCost : ℝ
  finalEstimateCost : ℝ
  schedule : sourceCost + ((W-1 : ℕ) : ℝ) * cycleCost + finalEstimateCost ≤ repairCost
  /-- Source recording and the final estimate are external to these full cycles. -/
  scoreLoss : loss ≤ s * (sourceCost +
    (∑ ω, weight ω * (score ω 0 - score ω (W-1))) + finalEstimateCost)

open scoped Classical

/-- Expected continuation score at each cutoff in the live recorder. -/
structure RepairSteps (weight : Ω → ℝ) (candidates : Ω → Finset α)
    (trial : Ω → Fin W → Option α) (s loss repairCost : ℝ) where
  score : ℕ → ℝ
  sourceCost : ℝ
  cycleCost : ℝ
  finalEstimateCost : ℝ
  step : ∀ j : Fin (W-1), score j.val - score (j.val+1) ≤ cycleCost +
    ∑ ω, if Outside (candidates ω) (trial ω) (rootCycleSlot j) then weight ω else 0
  schedule : sourceCost + ((W-1 : ℕ) : ℝ) * cycleCost + finalEstimateCost ≤ repairCost
  scoreLoss : loss ≤ s * (sourceCost + (score 0 - score (W-1)) + finalEstimateCost)

def RootRepairAt.toSteps {weight : Ω → ℝ} {candidates : Ω → Finset α}
    {trial : Ω → Fin W → Option α} {s loss repairCost : ℝ}
    (R : RootRepairAt weight candidates trial s loss repairCost) (hp : ∀ ω, 0 ≤ weight ω) :
    RepairSteps weight candidates trial s loss repairCost := by
  let outsideMass (j : Fin W) : ℝ := ∑ ω, if Outside (candidates ω) (trial ω) j then weight ω else 0
  let score (i : ℕ) : ℝ := ∑ ω, weight ω * R.score ω i
  have diff (i j : ℕ) : score i - score j = ∑ ω, weight ω * (R.score ω i - R.score ω j) := by
    simp only [score, mul_sub, Finset.sum_sub_distrib]
  refine ⟨score,R.sourceCost,R.cycleCost,R.finalEstimateCost,?_,R.schedule,?_,⟩
  · intro j
    rw [diff]
    change _ ≤ R.cycleCost + outsideMass (rootCycleSlot j)
    refine le_trans ?_ (add_le_add (R.groupedCycle j) (le_refl (outsideMass (rootCycleSlot j))))
    dsimp [outsideMass]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    by_cases active : rootCycleSlot j < R.stop ω
    · rw [ite_eq_left active]
      by_cases out : Outside (candidates ω) (trial ω) (rootCycleSlot j)
      · rw [ite_eq_left out]
        have h := mul_le_mul_of_nonneg_left
          (show R.grouped ω j - R.score ω (j.val+1) ≤ 1 by
            linarith only [R.grouped_le_one ω j, R.score_nonneg ω (j.val+1)]) (hp ω)
        linarith only [h]
      · rw [ite_eq_right out, R.sameRepair ω j active out, add_zero]
    · rw [ite_eq_right active, R.frozen ω j (le_of_not_gt active), sub_self, mul_zero, zero_add]
      split <;> simp [hp]
  · rw [diff]
    exact R.scoreLoss

theorem RepairSteps.bound {weight : Ω → ℝ} {candidates : Ω → Finset α}
    {trial : Ω → Fin W → Option α} {s loss repairCost : ℝ}
    (R : RepairSteps weight candidates trial s loss repairCost)
    (hp : ∀ ω, 0 ≤ weight ω) (hs : 0 ≤ s) :
    loss ≤ s * (repairCost + (W : ℝ) *
      uniformStopMass weight (fun ω => Outside (candidates ω) (trial ω))) := by
  classical
  let outsideMass (j : Fin W) : ℝ :=
    ∑ ω, if Outside (candidates ω) (trial ω) j then weight ω else 0
  have hn (j : Fin W) : 0 ≤ outsideMass j := by
    apply Finset.sum_nonneg
    intro ω _
    split <;> simp [hp]
  have total : (∑ j : Fin (W-1), (R.score j.val - R.score (j.val+1))) = R.score 0 - R.score (W-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => R.score j - R.score (j+1))]
    simpa only [neg_sub_neg] using Finset.sum_range_sub (fun j => -R.score j) (W-1)
  have keep : (∑ j : Fin (W-1), outsideMass (rootCycleSlot j)) ≤ ∑ j, outsideMass j := by
    have hinj : Function.Injective (@rootCycleSlot W) := fun a b h =>
      Fin.ext (congrArg (fun i : Fin W => i.val) h)
    rw [← Finset.sum_image (f := outsideMass) (s := Finset.univ) (g := rootCycleSlot)
      (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hn j)
  have avg : (∑ j, outsideMass j) = (W : ℝ) *
      uniformStopMass weight (fun ω => Outside (candidates ω) (trial ω)) := by
    by_cases hW : W = 0
    · subst W
      simp
    · unfold uniformStopMass
      dsimp [outsideMass]
      field_simp
  have allSteps := Finset.sum_le_sum (s := Finset.univ) (fun j _ => R.step j)
  change (∑ j : Fin (W-1), _) ≤ ∑ j : Fin (W-1), (R.cycleCost + outsideMass (rootCycleSlot j)) at allSteps
  rw [total, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at allSteps
  refine R.scoreLoss.trans (mul_le_mul_of_nonneg_left ?_ hs)
  linarith only [allSteps, keep, avg, R.schedule]

theorem RootRepairAt.bound {weight : Ω → ℝ} {candidates : Ω → Finset α}
    {trial : Ω → Fin W → Option α} {s loss repairCost : ℝ}
    (R : RootRepairAt weight candidates trial s loss repairCost)
    (hp : ∀ ω, 0 ≤ weight ω) (hs : 0 ≤ s) :
    loss ≤ s * (repairCost + (W : ℝ) *
      uniformStopMass weight (fun ω => Outside (candidates ω) (trial ω))) :=
  (R.toSteps hp).bound hp hs

end

end OwfCommit
