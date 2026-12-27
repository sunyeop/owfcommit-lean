import OwfCommit.Recording.RecordingBudget
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Recording bounds averaged over public contexts

The recording experiments share a trial count and retain their original context and path
weights. Bounding the average probability of a successful pair suffices to control both the
missed mass and the recording loss.
-/
namespace OwfCommit

open RecordingCoverage
open scoped Classical ENNReal
noncomputable section

/-- Original public-context weights are used for every term. The paths
inside a context retain their own unnormalized weights, including aborts. -/
def recordingAverage {Θ : Type} [Fintype Θ] (context : PMF Θ) (f : Θ → ℝ) : ℝ :=
  ∑ θ, (context θ).toReal * f θ

theorem recordingAverage_const {Θ : Type} [Fintype Θ] (context : PMF Θ) (x : ℝ) :
    recordingAverage context (fun _ => x) = x := by
  unfold recordingAverage
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun θ _ => context.apply_ne_top θ),
    ← tsum_fintype (L := SummationFilter.unconditional Θ), context.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-- All contexts have the same source trial count `T`. The pair bound is
applied to the original mixed experiment after averaging the coverage. -/
structure RecordingMixture (W : ℕ) (s tol miss loss pair tau : ℝ) where
  Context : Type
  [finiteContext : Fintype Context]
  context : PMF Context
  missAt : Context → ℝ
  lossAt : Context → ℝ
  pairAt : Context → ℝ
  component : ∀ θ, RecordingBoundsAt W s tol (missAt θ) (lossAt θ) (pairAt θ) tau
  T : ℝ
  sourceLength : ∀ θ, (component θ).T = T
  miss_le : miss ≤ recordingAverage context missAt
  loss_le : loss ≤ recordingAverage context lossAt
  pair_eq : pair = recordingAverage context pairAt

attribute [instance] RecordingMixture.finiteContext

namespace RecordingMixture

variable {W : ℕ} {s tol miss loss pair tau : ℝ}
  (M : RecordingMixture W s tol miss loss pair tau)

private abbrev avg (f : M.Context → ℝ) : ℝ := recordingAverage M.context f

private theorem avg_mono {f g : M.Context → ℝ} (h : ∀ θ, f θ ≤ g θ) : M.avg f ≤ M.avg g :=
  Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ) ENNReal.toReal_nonneg

private theorem avg_add (f g : M.Context → ℝ) :
    M.avg (fun θ => f θ + g θ) = M.avg f + M.avg g := by
  simp only [avg, recordingAverage, mul_add, Finset.sum_add_distrib]

private theorem avg_mul (a : ℝ) (f : M.Context → ℝ) :
    M.avg (fun θ => a * f θ) = a * M.avg f := by
  unfold avg recordingAverage
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => mul_left_comm _ _ _

include M in
theorem totals (hW : 0 < W) (hs : 0 ≤ s) (htol : 0 ≤ tol) (hp : pair < tau) :
    miss ≤ s * (4 * tol) ∧ loss ≤ s * (4 * tol) := by
  have hT : 0 ≤ M.T := by
    have nonneg := M.avg_mono (fun θ => (M.component θ).source.trials_nonneg)
    simpa only [M.sourceLength, recordingAverage_const] using nonneg
  have hpairBudget : M.T * tau ≤ tol / W := by
    have budget := M.avg_mono (fun θ => (M.component θ).pairBudget)
    simpa only [M.sourceLength, recordingAverage_const] using budget
  have hpair := (mul_le_mul_of_nonneg_left hp.le hT).trans hpairBudget
  have leaf : M.avg (fun θ => (M.component θ).leafSample) ≤ tol / W := by
    simpa only [recordingAverage_const] using M.avg_mono (fun θ => (M.component θ).leafSampleBound)
  have finiteErr : M.avg (fun θ => (M.component θ).finiteErr) ≤ tol / W := by
    simpa only [recordingAverage_const] using M.avg_mono (fun θ => (M.component θ).finiteErrBound)
  have cover := M.avg_mono (fun θ => (M.component θ).coverage)
  simp only [M.sourceLength, avg_add, avg_mul, ← M.pair_eq] at cover
  have hmu : M.avg (fun θ => (M.component θ).mu) ≤ (3 * tol) / W := by
    linarith only [cover, leaf, hpair, finiteErr, mul_div_assoc 3 tol (W : ℝ)]
  have hW1 : 1 ≤ (W : ℝ) := by exact_mod_cast hW
  have hmu' := hmu.trans (div_le_self (by positivity) hW1)
  have hout := (le_div_iff₀ (by positivity : (0 : ℝ) < W)).mp hmu
  let fresh (θ : M.Context) : ℝ :=
    uniformStopMass (M.component θ).weight (fun ω => Fresh ((M.component θ).trial ω))
  have oneFresh (θ : M.Context) : fresh θ ≤ tol + (M.component θ).mu := by
    let B := M.component θ
    have bound := uniform_stop_fresh_le B.weight B.candidates B.trial hW B.weight_nonneg
      (by simpa only [Finset.card_map] using B.rootCount.candidateMean) (le_rfl : B.mu ≤ B.mu)
    exact bound.trans (add_le_add B.listBudget (le_rfl : B.mu ≤ B.mu))
  have hFresh := M.avg_mono oneFresh
  simp only [avg_add, recordingAverage_const] at hFresh
  have hmiss : M.avg fresh ≤ 4 * tol := by linarith only [hFresh, hmu']
  have missSteps := M.avg_mono (fun θ => (M.component θ).missingMass)
  change M.avg M.missAt ≤ M.avg (fun θ => s * fresh θ) at missSteps
  rw [avg_mul] at missSteps
  have repair := M.avg_mono (fun θ => (M.component θ).repairBudget)
  simp only [recordingAverage_const] at repair
  have lossSteps := M.avg_mono (fun θ => (M.component θ).repair.bound (M.component θ).weight_nonneg hs)
  change M.avg M.lossAt ≤ M.avg (fun θ => s * ((M.component θ).repairCost +
    (W : ℝ) * (M.component θ).mu)) at lossSteps
  simp only [avg_mul, avg_add] at lossSteps
  have hloss : M.avg (fun θ => (M.component θ).repairCost) +
      (W : ℝ) * M.avg (fun θ => (M.component θ).mu) ≤ 4 * tol := by
    linarith only [repair, hout, mul_comm (M.avg (fun θ => (M.component θ).mu)) (W : ℝ)]
  exact ⟨M.miss_le.trans (missSteps.trans (mul_le_mul_of_nonneg_left hmiss hs)),
    M.loss_le.trans (lossSteps.trans (mul_le_mul_of_nonneg_left hloss hs))⟩

end RecordingMixture

/-- Recording bounds for either one implementation or a public mixture
of implementations with their own source classifications. -/
inductive RecordingCertificate (W : ℕ) (s tol miss loss pair tau : ℝ) where
  | single : RecordingBoundsAt W s tol miss loss pair tau → RecordingCertificate W s tol miss loss pair tau
  | mixture : RecordingMixture W s tol miss loss pair tau → RecordingCertificate W s tol miss loss pair tau

theorem RecordingCertificate.totals {W : ℕ} {s tol miss loss pair tau : ℝ}
    (B : RecordingCertificate W s tol miss loss pair tau)
    (hW : 0 < W) (hs : 0 ≤ s) (htol : 0 ≤ tol) (hp : pair < tau) :
    miss ≤ s * (4 * tol) ∧ loss ≤ s * (4 * tol) :=
  match B with
  | .single B => B.totals hW hs htol hp
  | .mixture M => M.totals hW hs htol hp

end
end OwfCommit
