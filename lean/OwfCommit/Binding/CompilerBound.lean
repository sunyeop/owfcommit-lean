import OwfCommit.Quantum.ReflectionBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stopped-copy bound in Section 8. Each history carries its original
unconditional weight in its gap, acceptance and opposite-bit transition mass.
The two operational reductions supply per-copy success bounds. -/

namespace OwfCommit

noncomputable section
open scoped BigOperators

def ReflectedHistory.branchMass (h : ReflectedHistory) (branch selected : Bool) : ℝ :=
  if branch = selected then h.transition else 0

private theorem reflection_sum {K : Type*} [Fintype K] (h : K → ReflectedHistory)
    (ha : ∑ k, (h k).alpha ≤ 1) :
    2 * ∑ k, (h k).gap ≤ Real.sqrt (∑ k, (h k).transition) := by
  have point (k : K) : 2 * (h k).gap ≤ Real.sqrt (h k).alpha * Real.sqrt (h k).transition := by
    rw [← Real.sqrt_mul (h k).alpha_nonneg]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans (h k).bound
  calc
    2 * ∑ k, (h k).gap = ∑ k, 2 * (h k).gap := Finset.mul_sum ..
    _ ≤ ∑ k, Real.sqrt (h k).alpha * Real.sqrt (h k).transition :=
      Finset.sum_le_sum fun k _ => point k
    _ ≤ Real.sqrt (∑ k, (h k).alpha) * Real.sqrt (∑ k, (h k).transition) :=
      Real.sum_sqrt_mul_sqrt_le Finset.univ (fun k => (h k).alpha_nonneg)
        (fun k => (h k).transition_nonneg)
    _ ≤ 1 * Real.sqrt (∑ k, (h k).transition) := by
      gcongr
      simpa using Real.sqrt_le_sqrt ha
    _ = _ := one_mul _

/-- The honest fair coin is sampled only on histories still reaching its copy.
    Abort can further decrease their mass. -/
private theorem no_stop_mass (mass : ℕ → ℝ) (steps : ℕ) (start : mass 0 ≤ 1)
    (next : ∀ i < steps, mass (i+1) ≤ mass i / 2) :
    mass steps ≤ (1 / 2 : ℝ) ^ steps := by
  suffices ∀ i ≤ steps, mass i ≤ (1 / 2 : ℝ) ^ i from this _ le_rfl
  intro i
  induction i with
  | zero => simpa using fun (_ : 0 ≤ steps) => start
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    rw [pow_succ]
    linarith [next i hi]

private theorem hybrid_telescope (score : ℕ → ℝ) (copies : ℕ) :
    (∑ i : Fin copies, (score i - score (i.val+1))) = score 0 - score copies := by
  induction copies with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← sub_add_sub_cancel (score 0) (score n) (score (n+1))]
    simp [ih]

/-- The grid and copy counts include padding. The trial count is the padded
    list length. Zero-weight histories represent aborts and unused slots. -/
structure CompilerBoundsAt (grid copies trials : ℕ) (gap adv miss loss tail : ℝ) where
  grid_pos : 0 < grid
  copies_pos : 0 < copies
  /-- The XOR hybrid has this signed gap for each (possibly padded) share. -/
  shareGap : Fin grid → ℝ
  xorGap : gap = ∑ j, shareGap j
  /-- Correct-guess probability after inserting the first i recorders. -/
  guess : ℕ → ℝ
  initialGuess : guess 0 = (∑ j, (1 + shareGap j) / 2) / (grid : ℝ)
  copyLoss : Fin copies → ℝ
  localLoss : ∀ i : Fin copies, guess i - guess (i.val+1) ≤ copyLoss i
  totalLoss : ∑ i, copyLoss i ≤ loss
  historySlots : ℕ
  history : Fin copies × Fin historySlots → ReflectedHistory
  tookFirst : Fin copies × Fin historySlots → Bool
  acceptedMass : ∑ h, (history h).alpha ≤ 1
  unmatchedSlots : ℕ
  unmatched : Fin unmatchedSlots → ReflectedHistory
  finalGuess : guess copies = 1 / 2 +
    ((∑ u, (unmatched u).gap) + (∑ h, (history h).gap)) / 2
  /-- Pre-coin survival for the *real*, unpadded repetitions. -/
  realCopies : ℕ
  realCopies_le : realCopies ≤ copies
  remaining : ℕ → ℝ
  start : remaining 0 ≤ 1
  fairCoin : ∀ i < realCopies, remaining (i+1) ≤ remaining i / 2
  unmatchedMass : ∑ u, (unmatched u).alpha ≤ remaining realCopies
  tailBudget : ((1 / 2 : ℝ) ^ realCopies) / 2 ≤ tail
  /-- Conditional hash success given the chosen copy, and unconditional
      missing mass for the branch-2 trial on that copy's reached ensemble. -/
  collision : Fin copies → ℝ
  missing : Fin copies → ℝ
  branchOne : ∀ i, (∑ j, (history (i,j)).branchMass (tookFirst (i,j)) true) ≤
    (trials : ℝ) * collision i
  branchTwo : ∀ i, (∑ j, (history (i,j)).branchMass (tookFirst (i,j)) false) ≤ missing i
  uniformCollision : (∑ i, collision i) / (copies : ℝ) ≤ adv
  totalMiss : ∑ i, missing i ≤ miss

theorem CompilerBoundsAt.bound {grid copies trials : ℕ} {gap adv miss loss tail : ℝ}
    (B : CompilerBoundsAt grid copies trials gap adv miss loss tail) :
    gap / (grid : ℝ) ≤ tail +
      (1 / 2) * Real.sqrt ((copies : ℝ) * trials * adv + miss) + 2 * loss := by
  have hgrid : (grid : ℝ) ≠ 0 := by exact_mod_cast B.grid_pos.ne'
  have hcopies : 0 < (copies : ℝ) := by exact_mod_cast B.copies_pos
  have hinitial : B.guess 0 = 1 / 2 + (gap / (grid : ℝ)) / 2 := by
    rw [B.initialGuess]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← B.xorGap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hhybrid : B.guess 0 - B.guess copies ≤ loss := by
    rw [← hybrid_telescope]
    exact (Finset.sum_le_sum fun i _ => B.localLoss i).trans B.totalLoss
  have htail : ∑ u, (B.unmatched u).gap ≤ tail := by
    have small : ∑ u, (B.unmatched u).gap ≤ (∑ u, (B.unmatched u).alpha) * (2 : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro u _
      exact (le_abs_self _).trans (by simpa only [div_eq_mul_inv] using (B.unmatched u).abs_gap_le)
    have := no_stop_mass B.remaining B.realCopies B.start B.fairCoin
    linarith only [small, this, B.unmatchedMass, B.tailBudget]
  have hper (i : Fin copies) :
      ∑ j, (B.history (i,j)).transition ≤ (trials : ℝ) * B.collision i + B.missing i := by
    calc
      _ = ∑ j, ((B.history (i,j)).branchMass (B.tookFirst (i,j)) true +
        (B.history (i,j)).branchMass (B.tookFirst (i,j)) false) := by
        apply Finset.sum_congr rfl
        intro j _
        cases B.tookFirst (i,j) <;> simp [ReflectedHistory.branchMass]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (B.branchOne i) (B.branchTwo i)
  have hr : ∑ h, (B.history h).transition ≤ (copies : ℝ) * trials * adv + miss := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ((trials : ℝ) * B.collision i + B.missing i) :=
        Finset.sum_le_sum fun i _ => hper i
      _ = (trials : ℝ) * (∑ i, B.collision i) + ∑ i, B.missing i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (trials : ℝ) * (adv * copies) + miss :=
        add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ hcopies).mp B.uniformCollision)
          (Nat.cast_nonneg _)) B.totalMiss
      _ = _ := by ring
  have hreflect := (reflection_sum B.history B.acceptedMass).trans (Real.sqrt_le_sqrt hr)
  rw [hinitial, B.finalGuess] at hhybrid
  linarith only [hhybrid, hreflect, htail]

end
end OwfCommit
