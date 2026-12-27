import Mathlib.Probability.Distributions.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Permutation sampling with a fixed trial limit

Draw indices from a power-of-two range and use a fallback permutation if every trial fails.
After `t` trials the expectation of any score in `[0,1]` differs from its uniform expectation
by at most `2^(-t)`.
-/
namespace OwfCommit.PermutationSampling

open scoped ENNReal

noncomputable section

/-- The bit-string index range uses exactly `Nat.clog 2 N` fair bits. -/
def padded (N : ℕ) : ℕ := 2 ^ Nat.clog 2 N

instance (N : ℕ) : NeZero (padded N) := ⟨by unfold padded; positivity⟩

private theorem le_padded (N : ℕ) : N ≤ padded N := Nat.le_pow_clog (by decide) N

private theorem padded_le_twice {N : ℕ} (hN : 0 < N) : padded N ≤ 2 * N := by
  by_cases h : 1 < N
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos (b := 2) (by decide) h).ne'
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    rw [hk, Nat.pred_succ] at hlt
    rw [padded, hk, pow_succ, mul_comm (2 ^ k) 2]
    exact Nat.mul_le_mul_left 2 hlt.le
  · have he : N = 1 := by omega
    simp [he, padded]

/-- Draw an independent index at each trial and return the fallback if every index was rejected. -/
def sample {N : ℕ} (fallback : Fin N) : ℕ → PMF (Fin N)
  | 0 => PMF.pure fallback
  | trials + 1 => (PMF.uniformOfFintype (Fin (padded N))).bind fun i =>
      if hi : i.val < N then PMF.pure ⟨i.val, hi⟩ else sample fallback trials

def expectation {Ω : Type*} [Fintype Ω] (p : PMF Ω) (score : Ω → ℝ) : ℝ :=
  ∑ x, (p x).toReal * score x

private theorem expectation_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (F : α → PMF β) (score : β → ℝ) :
    expectation (p.bind F) score = ∑ a, (p a).toReal * expectation (F a) score := by
  have h (b : β) : ((p.bind F) b).toReal = ∑ a, (p a).toReal * ((F a) b).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((F a).apply_ne_top b)
  simp only [expectation, h, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem expectation_pure {Ω : Type*} [Fintype Ω] (x : Ω) (score : Ω → ℝ) :
    expectation (.pure x) score = score x := by
  classical
  unfold expectation
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

private theorem expectation_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (score : Ω → ℝ) :
    expectation (PMF.uniformOfFintype Ω) score = (∑ x, score x) / Fintype.card Ω := by
  simp only [expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, div_eq_inv_mul]

/-- Probability that a single padded index is rejected. -/
def rejection (N : ℕ) : ℝ := ((padded N - N : ℕ) : ℝ) / padded N

private theorem rejection_nonneg (N : ℕ) : 0 ≤ rejection N := by
  unfold rejection
  positivity

private theorem rejection_le_half {N : ℕ} (hN : 0 < N) : rejection N ≤ 1 / 2 := by
  unfold rejection
  rw [Nat.cast_sub (le_padded N)]
  have hp₀ : 0 < (padded N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (padded N))
  apply (div_le_iff₀ hp₀).2
  have hp : (padded N : ℝ) ≤ 2 * N := by exact_mod_cast padded_le_twice hN
  linarith only [hp]

private theorem sum_padded {N : ℕ} (score : Fin N → ℝ) (value : ℝ) :
    (∑ i : Fin (padded N), if hi : i.val < N then score ⟨i.val, hi⟩ else value) =
      (∑ i, score i) + ((padded N - N : ℕ) : ℝ) * value := by
  let e : Fin (N + (padded N - N)) ≃ Fin (padded N) := finCongr (Nat.add_sub_of_le (le_padded N))
  let f (i : Fin (padded N)) := if hi : i.val < N then score ⟨i.val, hi⟩ else value
  have hh (i : Fin N) : f (e (Fin.castAdd (padded N - N) i)) = score i := by
    have hi : (e (Fin.castAdd (padded N - N) i)).val < N := i.isLt
    unfold f
    rw [dite_eq_left hi]
    rfl
  have ht (i : Fin (padded N - N)) : f (e (Fin.natAdd N i)) = value := by
    have hi : ¬ (e (Fin.natAdd N i)).val < N := by
      change ¬ N + i.val < N
      omega
    unfold f
    rw [dite_eq_right hi]
  change (∑ i, f i) = _
  rw [← e.sum_comp f, Fin.sum_univ_add]
  simp only [hh, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sample_succ {N : ℕ} (fallback : Fin N) (t : ℕ) (score : Fin N → ℝ) :
    expectation (sample fallback (t + 1)) score =
      (∑ i, score i) / padded N + rejection N * expectation (sample fallback t) score := by
  rw [sample, expectation_bind]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  have h (i : Fin (padded N)) :
      expectation (if hi : i.val < N then PMF.pure ⟨i.val, hi⟩ else sample fallback t) score =
        if hi : i.val < N then score ⟨i.val, hi⟩ else expectation (sample fallback t) score := by
    split <;> simp [expectation_pure]
  simp_rw [h, sum_padded]
  unfold rejection
  ring

/-- Exact score difference after bounded rejection. The only discrepancy is from exhaustion,
whose weight is the one-trial rejection probability raised to the trial count. -/
theorem expectation_sample_sub_uniform {N : ℕ} [NeZero N] (fallback : Fin N) (t : ℕ)
    (score : Fin N → ℝ) :
    expectation (sample fallback t) score - expectation (PMF.uniformOfFintype (Fin N)) score =
      rejection N ^ t * (score fallback - expectation (PMF.uniformOfFintype (Fin N)) score) := by
  let μ := expectation (PMF.uniformOfFintype (Fin N)) score
  change expectation (sample fallback t) score - μ = rejection N ^ t * (score fallback - μ)
  have h : (∑ i, score i) / padded N = (1 - rejection N) * μ := by
    rw [show μ = (∑ i, score i) / N by simp [μ, expectation_uniform], rejection,
      Nat.cast_sub (le_padded N)]
    have hp : (padded N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (padded N)
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp [hp, hn]
    ring
  induction t with
  | zero => rw [sample, expectation_pure, pow_zero, one_mul]
  | succ t ih =>
    rw [sample_succ, h, pow_succ]
    linarith only [congrArg (fun r : ℝ => rejection N * r) ih]

/-- A bounded statistical test distinguishes the sampler from uniform by at most `2⁻ᵗ`. -/
theorem abs_expectation_sample_sub_uniform_le {N : ℕ} [NeZero N] (fallback : Fin N) (t : ℕ)
    (score : Fin N → ℝ) (hscore : ∀ i, score i ∈ Set.Icc 0 1) :
    |expectation (sample fallback t) score - expectation (PMF.uniformOfFintype (Fin N)) score| ≤
      (1 / 2 : ℝ) ^ t := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hμ₀ : 0 ≤ expectation (PMF.uniformOfFintype (Fin N)) score := by
    rw [expectation_uniform]
    exact div_nonneg (Finset.sum_nonneg fun i _ => (hscore i).1) (Nat.cast_nonneg _)
  have hμ₁ : expectation (PMF.uniformOfFintype (Fin N)) score ≤ 1 := by
    rw [expectation_uniform, Fintype.card_fin]
    apply (div_le_iff₀ hn).2
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (1 : ℝ)) (fun i _ => (hscore i).2)
  have hdiff : |score fallback - expectation (PMF.uniformOfFintype (Fin N)) score| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [(hscore fallback).1, hμ₁], by linarith only [(hscore fallback).2, hμ₀]⟩
  rw [expectation_sample_sub_uniform, abs_mul, abs_of_nonneg (pow_nonneg (rejection_nonneg N) _)]
  refine (mul_le_of_le_one_right (pow_nonneg (rejection_nonneg N) _) hdiff).trans ?_
  exact pow_le_pow_left₀ (rejection_nonneg N) (rejection_le_half (Nat.pos_of_ne_zero (NeZero.ne N))) _

/-- Decode the accepted integer into a permutation using the supplied bijection. -/
def samplePermutation {N h : ℕ} (decode : Fin N ≃ Equiv.Perm (Fin h))
    (fallback : Equiv.Perm (Fin h)) (t : ℕ) : PMF (Equiv.Perm (Fin h)) :=
  (sample (decode.symm fallback) t).map decode

private theorem map_apply_equiv {α β : Type*} (e : α ≃ β) (p : PMF α) (x : β) :
    (p.map e) x = p (e.symm x) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp
  · intro a ha
    have he : x ≠ e a := fun h => ha (e.eq_symm_apply.mpr h.symm)
    simp [he]

/-- Any bounded test of the sampled permutation, including a test of the relabeled cycle,
has at most the exhaustion bias. The decoder is supplied as a bijection. -/
theorem abs_expectation_permutation_sub_uniform_le {N h : ℕ} [NeZero N]
    (decode : Fin N ≃ Equiv.Perm (Fin h)) (fallback : Equiv.Perm (Fin h)) (t : ℕ)
    (score : Equiv.Perm (Fin h) → ℝ) (hscore : ∀ x, score x ∈ Set.Icc 0 1) :
    |expectation (samplePermutation decode fallback t) score -
      expectation (PMF.uniformOfFintype (Equiv.Perm (Fin h))) score| ≤ (1 / 2 : ℝ) ^ t := by
  have hmap (p : PMF (Fin N)) : expectation (p.map decode) score = expectation p (score ∘ decode) := by
    unfold expectation
    rw [← decode.sum_comp (fun x => ((p.map decode) x).toReal * score x)]
    simp only [map_apply_equiv, Equiv.symm_apply_apply, Function.comp_apply]
  have hu : (PMF.uniformOfFintype (Fin N)).map decode = PMF.uniformOfFintype (Equiv.Perm (Fin h)) := by
    ext x
    rw [map_apply_equiv, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_congr decode]
  rw [samplePermutation, ← hu, hmap, hmap]
  exact abs_expectation_sample_sub_uniform_le (decode.symm fallback) t (score ∘ decode)
    (fun i => hscore (decode i))

end
end OwfCommit.PermutationSampling
