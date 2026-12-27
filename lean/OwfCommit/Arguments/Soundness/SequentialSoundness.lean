import OwfCommit.Commitment.GapAsymptotics
import OwfCommit.Commitment.ExponentialHiding
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Sequential soundness with one backward selection

The reduction scans the rounds backwards and selects the first head. It runs
the prefix once on the generated false instance and sends a successful prefix
to the actual one-round verifier. An unsuccessful prefix and an all-tails
scan both use the honest-challenge strategy with acceptance `1/2`.
-/

namespace OwfCommit.SequentialSoundness

open Filter
open scoped ENNReal

noncomputable section

private def fair : PMF Bool := PMF.uniformOfFintype Bool

private theorem fair_apply (b : Bool) : fair b = (2 : ℝ≥0∞)⁻¹ := by
  simp [fair]

private theorem fair_real (b : Bool) : (fair b).toReal = 1 / 2 := by
  norm_num [fair_apply, one_div]

private theorem bind_real {α β : Type*} [Fintype α] (p : PMF α) (F : α → PMF β) (b : β) :
    ((p.bind F) b).toReal = ∑ a, (p a).toReal * ((F a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((F a).apply_ne_top b)

private theorem sum_real {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have hsum : (∑ a, p a) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional α), p.tsum_coe]
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hsum, ENNReal.toReal_one]

private def onHead (p : PMF (Bool × Bool)) : PMF Bool :=
  p.bind fun (prefixPassed, accepted) => if prefixPassed then PMF.pure accepted else fair

private theorem onHead_mass (p : PMF (Bool × Bool)) : (onHead p true).toReal =
    (p (true, true)).toReal + (1 - ((p.map Prod.fst) true).toReal) / 2 := by
  have hprefix : ((p.map Prod.fst) true).toReal =
      (p (true, false)).toReal + (p (true, true)).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp [Fintype.sum_prod_type, add_comm]
    · intro a _
      split_ifs
      · exact p.apply_ne_top a
      · simp
  have hsum := sum_real p
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  rw [onHead, bind_real, hprefix]
  simp [Fintype.sum_prod_type, fair_real, PMF.pure_apply]
  linarith only [hsum]

/-- At zero-based index `j`, the first flag is success of the first `j`
rounds and the joint event is success through round `j + 1`. Both are
measured under the original law of the generated instance and prover state.
The equations express consistency of adjacent prefix marginals. -/
structure PrefixExperiment where
  trial : ℕ → PMF (Bool × Bool)
  prefix_zero : ((trial 0).map Prod.fst) true = 1
  prefix_succ : ∀ j, ((trial (j + 1)).map Prod.fst) true = trial j (true, true)

namespace PrefixExperiment

variable (E : PrefixExperiment)

def pass : ℕ → ℝ
  | 0 => 1
  | j + 1 => (E.trial j (true, true)).toReal

theorem prefix_mass (j : ℕ) : (((E.trial j).map Prod.fst) true).toReal = E.pass j := by
  cases j with
  | zero => simp [E.prefix_zero, pass]
  | succ j => rw [E.prefix_succ]; rfl

/-- A head runs the selected trial, with a half-success fallback if its
prefix fails. A tail continues backwards. Reaching zero is the all-tails case. -/
def selectedExperiment : ℕ → PMF Bool
  | 0 => fair
  | j + 1 => fair.bind fun head => if head then onHead (E.trial j) else selectedExperiment j

def selectedAcceptance (k : ℕ) : ℝ := (E.selectedExperiment k true).toReal

theorem selectedAcceptance_succ (k : ℕ) : E.selectedAcceptance (k + 1) =
    (E.selectedAcceptance k + E.pass (k + 1) + (1 - E.pass k) / 2) / 2 := by
  rw [selectedAcceptance, selectedExperiment, bind_real]
  rw [Fintype.sum_bool]
  change (fair true).toReal * (onHead (E.trial k) true).toReal +
    (fair false).toReal * E.selectedAcceptance k = _
  rw [fair_real, fair_real, onHead_mass, E.prefix_mass]
  change (1 / 2 : ℝ) * (E.pass (k + 1) + (1 - E.pass k) / 2) +
    1 / 2 * E.selectedAcceptance k = _
  ring

/-- The manuscript's telescoping identity. The failed-prefix contributions
are in the fallback term, with their original weights. -/
theorem selectedAcceptance_gap (k : ℕ) : E.selectedAcceptance k - 1 / 2 =
    (E.pass k - (1 / 2 : ℝ) ^ k) / 2 := by
  induction k with
  | zero => simp [selectedAcceptance, selectedExperiment, pass, fair_real]
  | succ k ih =>
    rw [selectedAcceptance_succ, pow_succ]
    linarith only [ih]

end PrefixExperiment

/-- A uniform one-round theorem applies to the single compiled strategy.
The realization hypothesis quantifies over one program across all lengths. -/
theorem sequential_gap_negligible {Program : Type*} {accept : Program → ℕ → ℝ}
    (oneRound : ∀ A, Negligible (fun n => ENNReal.ofReal (accept A n - 1 / 2)))
    (E : ℕ → PrefixExperiment) (rounds : ℕ → ℕ)
    (realize : ∃ A : Program, ∀ᶠ n in atTop, accept A n = (E n).selectedAcceptance (rounds n)) :
    Negligible (fun n => ENNReal.ofReal ((E n).pass (rounds n) - (1 / 2 : ℝ) ^ rounds n)) := by
  obtain ⟨A, hA⟩ := realize
  apply negligible_of_eventual_upper_bound ((oneRound A).add (oneRound A))
  apply hA.mono
  intro n hn
  have hg := (E n).selectedAcceptance_gap (rounds n)
  have he : (E n).pass (rounds n) - (1 / 2 : ℝ) ^ rounds n = 2 * (accept A n - 1 / 2) := by
    linarith only [hg, hn]
  dsimp only
  rw [he, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
  simp [two_mul]

/-- The total acceptance probability is negligible whenever the ideal
fair-coin baseline and the compiled strategy's one-round excess are negligible. -/
theorem sequential_acceptance_negligible {Program : Type*} {accept : Program → ℕ → ℝ}
    (oneRound : ∀ A, Negligible (fun n => ENNReal.ofReal (accept A n - 1 / 2)))
    (E : ℕ → PrefixExperiment) (rounds : ℕ → ℕ)
    (realize : ∃ A : Program, ∀ᶠ n in atTop, accept A n = (E n).selectedAcceptance (rounds n))
    (ideal : Negligible (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ rounds n))) :
    Negligible (fun n => ENNReal.ofReal ((E n).pass (rounds n))) := by
  have hgap := sequential_gap_negligible oneRound E rounds realize
  apply negligible_of_eventual_upper_bound (ideal.add hgap)
  apply Eventually.of_forall
  intro n
  change ENNReal.ofReal ((E n).pass (rounds n)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ rounds n) +
    ENNReal.ofReal ((E n).pass (rounds n) - (1 / 2 : ℝ) ^ rounds n)
  by_cases h : (E n).pass (rounds n) ≤ (1 / 2 : ℝ) ^ rounds n
  · exact (ENNReal.ofReal_le_ofReal h).trans (le_self_add : _)
  · rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (le_of_not_ge h))]
    exact ENNReal.ofReal_le_ofReal (by linarith only [])

theorem half_pow_negligible_linear {rounds : ℕ → ℕ} (hs : ∀ᶠ n in atTop, n ≤ rounds n) :
    Negligible (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ rounds n)) := by
  apply negligible_of_eventually_le_exp (a := Real.log 2) (Real.log_pos (by norm_num)) hs
  apply Eventually.of_forall
  intro n
  unfold expEnvelope
  rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  norm_num [one_div]

/-- The manuscript's log-squared schedule, with `clog` giving the integer
ceiling of the base-two logarithm at positive lengths. -/
def logSquaredRounds (n : ℕ) : ℕ := max 1 ((Nat.clog 2 n) ^ 2)

theorem logSquaredRounds_le (n : ℕ) : logSquaredRounds n ≤ (n + 1) ^ 2 := by
  have hlog : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_self (by decide)).le
  exact max_le (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_left (hlog.trans (Nat.le_succ n)) _)

theorem half_pow_negligible_logSquared :
    Negligible (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ logSquaredRounds n)) := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k + 1)] with n hn
  let l := Nat.clog 2 n
  have hl : k < l := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    omega
  have hn' : n + 1 ≤ 2 ^ (l + 1) := by
    have hnle : n ≤ 2 ^ l := Nat.le_pow_clog (by decide) n
    have hpos : 0 < 2 ^ l := by positivity
    rw [pow_succ]
    omega
  have hexp : (l + 1) * k < logSquaredRounds n := calc
    (l + 1) * k = k * l + k := by ring
    _ < k * l + l := Nat.add_lt_add_left hl _
    _ = (k + 1) * l := by ring
    _ ≤ l ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right l (Nat.succ_le_of_lt hl)
    _ ≤ logSquaredRounds n := le_max_right _ _
  have hpow : (n + 1) ^ k < 2 ^ logSquaredRounds n := calc
    _ ≤ (2 ^ (l + 1)) ^ k := Nat.pow_le_pow_left hn' _
    _ = 2 ^ ((l + 1) * k) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) hexp
  rw [ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat,
    ← ENNReal.inv_pow, ← ENNReal.inv_pow]
  exact ENNReal.inv_lt_inv.mpr (by exact_mod_cast hpow)

theorem sequential_acceptance_negligible_logSquared {Program : Type*} {accept : Program → ℕ → ℝ}
    (oneRound : ∀ A, Negligible (fun n => ENNReal.ofReal (accept A n - 1 / 2)))
    (E : ℕ → PrefixExperiment)
    (realize : ∃ A : Program, ∀ᶠ n in atTop,
      accept A n = (E n).selectedAcceptance (logSquaredRounds n)) :
    Negligible (fun n => ENNReal.ofReal ((E n).pass (logSquaredRounds n))) :=
  sequential_acceptance_negligible oneRound E logSquaredRounds realize half_pow_negligible_logSquared

end

end OwfCommit.SequentialSoundness
