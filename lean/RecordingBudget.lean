import LeafOpeningCoverage
import SourceRecordCounting
import InternalCandidateCount
import RootRepairBudget
import Mathlib.Tactic.Linarith

/-!
# Finite recording budgets

Lemma 8.4 combines source coverage with the uniform stopping rule at the
root. Path weights retain the original mixture over variants and copies,
including losses from aborts. Multiplication by the padded copy count
recovers the total missing mass and disturbance used in the compiler.
-/

namespace OwfCommit

open RecordingCoverage

/-- The IH experiment sees the history that determines the root list.
Later trials and analytical witnesses may extend that history. -/
structure RootHistories {Ω : Type} [Fintype Ω] (weight : Ω → ℝ)
    (lists : Ω → Finset (List Bool)) where
  History : Type
  [finiteHistory : Fintype History]
  observe : Ω → History
  mass : History → ℝ
  list : History → Finset (List Bool)
  reads : ∀ z, lists z = list (observe z)
  marginal : ∀ g : History → ℝ, (∑ z, weight z * g (observe z)) = ∑ h, mass h * g h
  tree : InternalCandidateCount.TreeRootMixture mass list

attribute [instance] RootHistories.finiteHistory

theorem RootHistories.candidateMean {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {S : Ω → Finset (List Bool)}
    (R : RootHistories p S) : (∑ z, p z * (S z).card) ≤ 32 := by
  simp_rw [R.reads]
  exact (R.marginal (fun h => (R.list h).card)).trans_le R.tree.candidateMean

/-- Finite data and local bounds for one public length in the recording reduction. -/
structure RecordingBoundsAt (W : ℕ) (s tol miss loss pair tau : ℝ) where
  Path : Type
  [finitePath : Fintype Path]
  weight : Path → ℝ
  Label : Type
  encode : Label ↪ List Bool
  candidates : Path → Finset Label
  trial : Path → Fin W → Option Label
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  rootCount : RootHistories weight (fun ω => (candidates ω).map encode)
  missingMass : miss ≤ s * uniformStopMass weight (fun ω => Fresh (trial ω))
  T : ℝ
  leafSample : ℝ
  finiteErr : ℝ
  repairCost : ℝ
  source : SourceRecordCounting.SourceRecordingAt leafSample T pair
  openings : LeafOpeningCover source.sources weight candidates trial source.leafMiss finiteErr
  leafSampleBound : leafSample ≤ tol / W
  pairBudget : T * tau ≤ tol / W
  finiteErrBound : finiteErr ≤ tol / W
  listBudget : 32 / (W : ℝ) ≤ tol
  repairBudget : repairCost ≤ tol
  repair : RepairSteps weight candidates trial s loss repairCost

attribute [instance] RecordingBoundsAt.finitePath

/-- The probability of an actual accepted root opening outside the candidate
    set at the uniform stopping slot, including failures in the path measure. -/
noncomputable def RecordingBoundsAt.mu {W : ℕ} {s tol miss loss pair tau : ℝ}
    (B : RecordingBoundsAt W s tol miss loss pair tau) : ℝ :=
  uniformStopMass B.weight (fun ω => Outside (B.candidates ω) (B.trial ω))

theorem RecordingBoundsAt.coverage {W : ℕ} {s tol miss loss pair tau : ℝ}
    (B : RecordingBoundsAt W s tol miss loss pair tau) :
    B.mu ≤ B.leafSample + B.T * pair + B.finiteErr :=
  (B.openings.outside_le B.weight_nonneg).trans (add_le_add B.source.bound le_rfl)

/-- A rare pair event suffices for both recording error budgets. -/
theorem RecordingBoundsAt.totals {W : ℕ} {s tol miss loss pair tau : ℝ}
    (B : RecordingBoundsAt W s tol miss loss pair tau)
    (hW : 0 < W) (hs : 0 ≤ s) (htol : 0 ≤ tol) (hp : pair < tau) :
    miss ≤ s * (4 * tol) ∧ loss ≤ s * (4 * tol) := by
  have hpair := (mul_le_mul_of_nonneg_left hp.le B.source.trials_nonneg).trans B.pairBudget
  have hmu : B.mu ≤ (3 * tol) / W := by
    linarith only [B.coverage, B.leafSampleBound, hpair, B.finiteErrBound, mul_div_assoc 3 tol (W : ℝ)]
  have hW1 : 1 ≤ (W : ℝ) := by exact_mod_cast hW
  have hmu' := hmu.trans (div_le_self (by positivity) hW1)
  have hout : B.mu * W ≤ 3 * tol := (le_div_iff₀ (by positivity : (0 : ℝ) < W)).mp hmu
  have hfresh : _ ≤ 32 / (W : ℝ) + B.mu := uniform_stop_fresh_le B.weight B.candidates
    B.trial hW B.weight_nonneg (by simpa only [Finset.card_map] using B.rootCount.candidateMean) le_rfl
  have hmiss : uniformStopMass B.weight (fun ω => Fresh (B.trial ω)) ≤ 4 * tol := by
    linarith only [hfresh, B.listBudget, hmu']
  have hloss : B.repairCost + (W : ℝ) * B.mu ≤ 4 * tol := by
    linarith only [B.repairBudget, hout, mul_comm B.mu (W : ℝ)]
  exact ⟨B.missingMass.trans (mul_le_mul_of_nonneg_left hmiss hs),
    (B.repair.bound B.weight_nonneg hs).trans (mul_le_mul_of_nonneg_left hloss hs)⟩

end OwfCommit
