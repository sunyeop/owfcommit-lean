import V19TriangularPairs
import V19TriangularMean

/-! A cut in the actual triangular experiment leaves a projected survivor
set and the sender's chosen continuation before any remaining row is drawn. -/
namespace OwfCommit.V19TriangularTwo

open InteractiveHashing NativeIHSource V19CausalIH V19TriangularMean
open scoped Classical ENNReal
noncomputable section

/-- Average a continuation score at the cut after the first `j` challenges.
Each step uses the receiver's actual fresh row and projects the compatible set. -/
def cutExpect : (j r k : ℕ) → Finset (Bits (k+(r+j))) → Strategy (r+j) k →
    (Finset (Bits (k+r)) → Strategy r k → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, Γ, a, f => f Γ a
  | j+1, r, k, Γ, a, f => expect (PMF.uniformOfFintype (Bits (k+(r+j)))) fun row =>
      cutExpect j r k (next Γ row (a row).1) (a row).2 f

private theorem strategy_step {m k : ℕ} (Γ : Finset (Bits (k+(m+1))))
    (a : Strategy (m+1) k) (f : ℕ → ℝ≥0∞) :
    expect a.law (fun t => f (compatibleCount Γ t)) =
      expect (PMF.uniformOfFintype (Bits (k+m))) fun row =>
        expect (a row).2.law (fun t => f (compatibleCount (next Γ row (a row).1) t)) := by
  rw [Strategy.law, expect_map, uniformRows, expect_bind]
  have tails : (fun row : Bits (k+m) => expect ((uniformRows k m).map (row, ·))
      (fun rows => f (compatibleCount Γ (a.transcript rows)))) =
      fun row => expect (a row).2.law (fun t => f (compatibleCount (next Γ row (a row).1) t)) := by
    funext row
    rw [Strategy.law, expect_map, expect_map]
    congr 1
    funext later
    exact congrArg f (count_next Γ row (a row).1 ((a row).2.transcript later))
  erw [tails]

/-- Every count-based reward on the complete transcript is the suffix reward
averaged over the physical prefix. No conditioning on a future row occurs. -/
theorem cut_law (j r k : ℕ) (Γ : Finset (Bits (k+(r+j)))) (a : Strategy (r+j) k)
    (f : ℕ → ℝ≥0∞) :
    expect a.law (fun t => f (compatibleCount Γ t)) =
      cutExpect j r k Γ a (fun Δ b => expect b.law (fun t => f (compatibleCount Δ t))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine (strategy_step (m := r+j) Γ a f).trans ?_
    unfold cutExpect
    congr 1
    funext row
    exact ih _ _

theorem cut_mono (j r k : ℕ) (Γ : Finset (Bits (k+(r+j)))) (a : Strategy (r+j) k)
    {f g : Finset (Bits (k+r)) → Strategy r k → ℝ≥0∞} (h : ∀ Δ b, f Δ b ≤ g Δ b) :
    cutExpect j r k Γ a f ≤ cutExpect j r k Γ a g := by
  induction j with
  | zero => exact h Γ a
  | succ j ih => exact expect_mono _ fun row => ih _ _

theorem cut_mul (j r k : ℕ) (Γ : Finset (Bits (k+(r+j)))) (a : Strategy (r+j) k)
    (f : Finset (Bits (k+r)) → Strategy r k → ℝ≥0∞) (c : ℝ≥0∞) :
    cutExpect j r k Γ a (fun Δ b => f Δ b * c) = cutExpect j r k Γ a f * c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold cutExpect
    simp_rw [ih, expect, ← mul_assoc, ENNReal.tsum_mul_right]

theorem two_le_one {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    expect a.law (twoReward Γ) ≤ 1 := by
  apply expect_le_const
  intro t
  unfold twoReward
  split <;> simp

/-- A pair union bound capped at one is linear in the survivors at the cut. -/
theorem tail_linear {r k : ℕ} (Γ : Finset (Bits (k+r))) (a : Strategy r k) :
    expect a.law (twoReward Γ) ≤
      (Γ.card : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ((2 : ℝ)^r))⁻¹ := by
  let d : ℝ := (2 : ℝ)^r
  have dpos : 0 < d := by dsimp [d]; positivity
  let p : ℝ := (Γ.card : ℝ) / Real.sqrt d
  have pnonneg : 0 ≤ p := by dsimp [p]; positivity
  have pcalc : p^2 = (Γ.card : ℝ)^2 / d := by
    simp [p, div_pow, Real.sq_sqrt dpos.le]
  have target : (Γ.card : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt d)⁻¹ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Γ.card)]
    simp [p, div_eq_mul_inv]
  change _ ≤ (Γ.card : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt d)⁻¹
  rw [target]
  by_cases small : p ≤ 1
  · refine (V19TriangularPairs.strategy_two Γ a).trans ?_
    rw [V19TriangularPairs.distinctPairs_card]
    have mulCard : (Γ.card * (Γ.card - 1) : ℕ) ≤ Γ.card^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have scalar : ((2 : ℝ≥0∞)⁻¹)^r = ENNReal.ofReal d⁻¹ := by
      have invTwo : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      calc
        _ = (ENNReal.ofReal ((2 : ℝ)⁻¹))^r := congrArg (fun x : ℝ≥0∞ => x^r) invTwo.symm
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹)^r) := (ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) r).symm
        _ = _ := congrArg ENNReal.ofReal (inv_pow (2 : ℝ) r)
    calc
      _ ≤ ((Γ.card^2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast mulCard) zero_le
      _ = ENNReal.ofReal (p^2) := by
        rw [scalar, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), pcalc]
        push_cast
        rfl
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  · exact (two_le_one Γ a).trans (by simpa using ENNReal.ofReal_le_ofReal (le_of_not_ge small))

/-- The full two-survivor probability is bounded by the expected number of
labels at any cut times the square-root decay on its unseen suffix. -/
theorem two_le_cut (j r k : ℕ) (Γ : Finset (Bits (k+(r+j)))) (a : Strategy (r+j) k) :
    expect a.law (twoReward Γ) ≤ cutExpect j r k Γ a (fun Δ _ => Δ.card) *
      ENNReal.ofReal (Real.sqrt ((2 : ℝ)^r))⁻¹ := by
  change expect a.law (fun t => (fun n : ℕ => if 2 ≤ n then (1 : ℝ≥0∞) else 0)
    (compatibleCount Γ t)) ≤ _
  rw [cut_law j r k Γ a (fun n => if 2 ≤ n then 1 else 0), ← cut_mul]
  exact cut_mono j r k Γ a fun Δ b => tail_linear Δ b

/-- The same one-pivot potential controls the expected cardinality at a
deterministic cut, irrespective of the unobserved suffix continuation. -/
theorem cut_card_le (j r k : ℕ) (Γ : Finset (Bits (k+(r+j)))) (a : Strategy (r+j) k) :
    cutExpect j r k Γ a (fun Δ _ => Δ.card) ≤ ENNReal.ofReal (potential j Γ.card) := by
  induction j with
  | zero => simp [cutExpect, potential_zero]
  | succ j ih =>
    have step := expect_mono (PMF.uniformOfFintype (Bits (k+(r+j))))
      (fun row => ih (next Γ row (a row).1) (a row).2)
    refine step.trans ?_
    rw [uniform_average _ (fun _ => by unfold potential; positivity)]
    exact ENNReal.ofReal_le_ofReal <|
      (average_potential_le j _ (fun _ => Nat.cast_nonneg _)).trans
        (potential_step j (Nat.cast_nonneg _) (one_step Γ (fun row => (a row).1)))

private theorem count_rate {m k : ℕ} (Γ : Finset (Bits (k+m))) :
    (2 : ℝ)^k * labelDensity Γ = (Γ.card : ℝ) / (2 : ℝ)^m := by
  rw [labelDensity, pow_add]
  field_simp

private theorem tail_scale {r j : ℕ} {N : ℝ} (hN : (2 : ℝ)^j ≤ 2*N) :
    (26 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ((2 : ℝ)^r))⁻¹ ≤
      ENNReal.ofReal (52 * Real.sqrt (N / (2 : ℝ)^(r+j))) := by
  have ppos : (0 : ℝ) < 2^j := by positivity
  have Npos : 0 < N := by linarith
  have ratio : (0 : ℝ) ≤ N / 2^(r+j) := by positivity
  have sq : (26 / Real.sqrt ((2 : ℝ)^r))^2 ≤ (52 * Real.sqrt (N / 2^(r+j)))^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2^r), mul_pow,
      Real.sq_sqrt ratio, pow_add, ← mul_div_assoc]
    have base : (26 : ℝ)^2 * (2:ℝ)^j ≤ 52^2 * N := by nlinarith
    have dpos : (0 : ℝ) < 2^r := by positivity
    apply (div_le_div_iff₀ dpos (mul_pos dpos ppos)).2
    exact (by nlinarith [mul_le_mul_of_nonneg_left base dpos.le])
  have re : 26 / Real.sqrt ((2 : ℝ)^r) ≤ 52 * Real.sqrt (N / 2^(r+j)) := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp sq
  rw [show (26 : ℝ≥0∞) = ENNReal.ofReal 26 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 26)]
  exact ENNReal.ofReal_le_ofReal (by simpa [div_eq_mul_inv] using re)

/-- Native triangular two-label bound with an absolute constant and no
dimension factor. This controls every adaptive deterministic response tree. -/
theorem two {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    expect a.law (twoReward Γ) ≤ ENNReal.ofReal (52 * Real.sqrt ((Γ.card : ℝ) / (2 : ℝ)^m)) := by
  by_cases small : Γ.card ≤ 1
  · refine (V19TriangularPairs.strategy_two Γ a).trans ?_
    rw [V19TriangularPairs.distinctPairs_card, show Γ.card - 1 = 0 by omega]
    simp
  generalize log_eq : Nat.clog 2 Γ.card = j
  by_cases within : j ≤ m
  · have cardLe := log_eq ▸ Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) Γ.card
    have powLe : 2^j ≤ 2 * Γ.card := by
      have hpos := Nat.clog_pos (by decide : 1 < (2 : ℕ)) (by omega : 1 < Γ.card)
      have hprev := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < Γ.card)
      rw [log_eq] at hpos hprev
      have hj : j = (j - 1) + 1 := by omega
      calc
        2^j = 2^(j-1) * 2 := by rw [← pow_succ, ← hj]
        _ ≤ 2 * Γ.card := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (le_of_lt hprev)
    generalize rem_def : m - j = r
    have m_eq : m = r+j := by omega
    subst m
    have cutBound : cutExpect j r k Γ a (fun Δ _ => Δ.card) ≤ 26 := by
      refine (cut_card_le j r k Γ a).trans ?_
      rw [show (26 : ℝ≥0∞) = ENNReal.ofReal 26 by norm_num]
      apply ENNReal.ofReal_le_ofReal
      refine (potential_bound j _ (Nat.cast_nonneg _)).trans ?_
      have hcard : (Γ.card : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast cardLe
      have hratio : 2*(Γ.card : ℝ)/(2 : ℝ)^j ≤ 2 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      linarith
    exact (two_le_cut j r k Γ a).trans
      ((mul_le_mul_of_nonneg_right cutBound zero_le).trans (tail_scale (by exact_mod_cast powLe)))
  · have gt : 2^m < Γ.card :=
      Nat.lt_of_not_ge (fun h => within (log_eq ▸ (Nat.clog_le_iff_le_pow (by decide)).2 h))
    have ratio_ge : (1 : ℝ) ≤ (Γ.card : ℝ) / (2:ℝ)^m :=
      (le_div_iff₀ (by positivity)).2 (by simpa using (show (2:ℝ)^m ≤ (Γ.card:ℝ) by exact_mod_cast gt.le))
    have root_ge : (1 : ℝ) ≤ Real.sqrt ((Γ.card : ℝ) / (2:ℝ)^m) := by
      simpa using Real.sqrt_le_sqrt ratio_ge
    refine (two_le_one Γ a).trans ?_
    have enough : (1 : ℝ) ≤ 52 * Real.sqrt ((Γ.card : ℝ) / (2:ℝ)^m) := by linarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal enough

/-- Both classical fixed-set inputs hold for the native triangular sampler. -/
theorem fixedSet (m k : ℕ) : ClassicalFixedSet m k 52 := by
  refine ⟨mean, fun Γ a => ?_⟩
  by_cases small : Γ.card ≤ 1
  · refine (V19TriangularPairs.strategy_two Γ a).trans ?_
    rw [V19TriangularPairs.distinctPairs_card, show Γ.card - 1 = 0 by omega]
    simp
  have width : 1 ≤ k + m := by
    by_contra h
    have zero : k+m = 0 := by omega
    have cardBound := Finset.card_le_univ Γ
    exact small (by simpa [zero, Bits, Fintype.card_fun] using cardBound)
  refine (two Γ a).trans ?_
  rw [hnorvTwoRate, count_rate]
  apply ENNReal.ofReal_le_ofReal
  have widthPow : (1 : ℝ) ≤ ((k+m : ℕ) : ℝ)^4 :=
    one_le_pow₀ (by exact_mod_cast width)
  nlinarith [mul_nonneg (sub_nonneg.mpr widthPow)
    (Real.sqrt_nonneg ((Γ.card : ℝ) / (2:ℝ)^m))]

end
end OwfCommit.V19TriangularTwo





