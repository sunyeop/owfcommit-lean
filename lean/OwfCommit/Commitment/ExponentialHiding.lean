import OwfCommit.Model.PostQuantumOWF
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Negligibility of exponential hiding errors

Exponential decay at a positive rate gives a negligible error once the length is at least the
security parameter. Two terms may use different rates and lengths.
-/
namespace OwfCommit

open Asymptotics Filter
open scoped ENNReal Topology

/-- Exponential error at a finite input or compression length. -/
noncomputable def expEnvelope (a : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a * (m : ℝ)))

/-- Every natural power times the exponential error tends to zero. -/
theorem exponential_envelope_negligible {a : ℝ} (ha : 0 < a) :
    Negligible (fun n : ℕ => ENNReal.ofReal (Real.exp (-a * (n : ℝ)))) := by
  intro k
  have hreal := (Real.summable_pow_mul_exp_neg_nat_mul k ha).tendsto_atTop_zero
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun n => ?_
  change ENNReal.ofReal ((n : ℝ) ^ k * Real.exp (-a * n)) = _
  rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg n) k),
    ENNReal.ofReal_pow (Nat.cast_nonneg n)]
  simp

private theorem expEnvelope_antitone {a : ℝ} (ha : 0 < a) : Antitone (expEnvelope a) := by
  intro m n hmn
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast hmn) (neg_nonpos.mpr ha.le)

theorem negligible_of_eventual_upper_bound {p q : ℕ → ℝ≥0∞}
    (hq : Negligible q) (hpq : p ≤ᶠ[atTop] q) : Negligible p :=
  SuperpolynomialDecay.trans_eventuallyLE (Eventually.of_forall fun _ => zero_le)
    (superpolynomialDecay_zero _ _) hq (Eventually.of_forall fun _ => zero_le) hpq

/-- A mask error exponentially small in a length that eventually dominates n. -/
theorem negligible_of_eventually_le_exp {p : ℕ → ℝ≥0∞} {N : ℕ → ℕ} {a : ℝ}
    (ha : 0 < a) (hN : ∀ᶠ n in atTop, n ≤ N n)
    (hp : ∀ᶠ n in atTop, p n ≤ expEnvelope a (N n)) : Negligible p := by
  refine negligible_of_eventual_upper_bound (exponential_envelope_negligible ha) ?_
  filter_upwards [hN, hp] with n hn h
  exact h.trans (expEnvelope_antitone ha hn)

/-- A root error bounded by two exponentials, allowing different rates and lengths. -/
theorem negligible_of_eventually_le_exp_sum {p : ℕ → ℝ≥0∞} {N M : ℕ → ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hN : ∀ᶠ n in atTop, n ≤ N n) (hM : ∀ᶠ n in atTop, n ≤ M n)
    (hp : ∀ᶠ n in atTop, p n ≤ expEnvelope a (N n) + expEnvelope b (M n)) :
    Negligible p := by
  refine negligible_of_eventual_upper_bound
    ((exponential_envelope_negligible ha).add (exponential_envelope_negligible hb)) ?_
  filter_upwards [hN, hM, hp] with n hn hm h
  exact h.trans (add_le_add (expEnvelope_antitone ha hn) (expEnvelope_antitone hb hm))

end OwfCommit
