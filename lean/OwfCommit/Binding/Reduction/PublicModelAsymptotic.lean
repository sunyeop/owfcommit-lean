import OwfCommit.Recording.HeavySources.BindingBound
import OwfCommit.Binding.SecondPhase.SecondRateAsymptotic

/-! Bounds used to close the finite physical public test at one fixed
inverse power. The manuscript's second-phase and repetition rates are
negligible independently of the two executable reductions. -/
namespace OwfCommit.PublicModelAsymptotic

open Filter
open scoped ENNReal
noncomputable section

open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

theorem inverse_pos (n k : ℕ) : 0 < inversePower n k := by unfold inversePower; positivity

theorem inverse_le_one (n k : ℕ) : inversePower n k ≤ 1 := by
  unfold inversePower
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))

/-- Convert the negligible probability estimate to the real convention of
the native binding inequalities. -/
theorem eventually_toReal_lt {p : ℕ → ℝ≥0∞} (h : Negligible p) (k : ℕ) :
    ∀ᶠ n in atTop, (p n).toReal < inversePower n k := by
  filter_upwards [negligible_iff_eventually_lt_inv_pow.mp h k] with n hn
  rw [← OwfCommit.ofReal_inversePower] at hn
  have finite : p n ≠ ⊤ := ne_top_of_lt hn
  simpa [ENNReal.toReal_ofReal (inverse_pos n k).le] using
    (ENNReal.toReal_lt_toReal finite ENNReal.ofReal_ne_top).mpr hn

theorem scale_inverse {n k l : ℕ} {s p : ℝ} (hs : 0 ≤ s)
    (poly : s ≤ (↑(n+1) : ℝ)^l) (low : p ≤ inversePower n (k+l)) :
    s*p ≤ inversePower n k := by
  calc
    s*p ≤ s*inversePower n (k+l) := mul_le_mul_of_nonneg_left low hs
    _ ≤ (↑(n+1) : ℝ)^l * inversePower n (k+l) :=
      mul_le_mul_of_nonneg_right poly (inverse_pos n _).le
    _ = inversePower n k := by
      let x : ℝ := ↑(n+1)
      have hx : x ≠ 0 := by dsimp [x]; positivity
      unfold inversePower
      change x^l * (x⁻¹)^(k+l) = (x⁻¹)^k
      rw [pow_add]
      calc
        _ = (x⁻¹)^k * (x^l * (x⁻¹)^l) := by ring
        _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hx,one_pow,mul_one]

theorem repetition_small (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ)^(SequentialSoundness.logSquaredRounds n) < inversePower n k := by
  filter_upwards [eventually_toReal_lt SequentialSoundness.half_pow_negligible_logSquared k] with n h
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1/2 : ℝ)^SequentialSoundness.logSquaredRounds n)] using h

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)

theorem second_small (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
      (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)),
      RecordedBindingBound.epsilonFin I f n normal i ≤ inversePower n k := by
  let a := Real.log 2 / 210
  have aPos : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  filter_upwards [SecondRateAsymptotic.eventually_native I.wire f, eventually_ge_atTop (2 : ℕ),
    eventually_toReal_lt (exponential_envelope_negligible aPos) k] with n eventual two small normal i
  have nTwo : (2 : ℝ) ≤ n := by exact_mod_cast two
  have log : (1 : ℝ) ≤ Real.logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)).mpr
    simpa using nTwo
  have width : (n : ℝ) ≤ F.width n := by exact_mod_cast F.width_ge n
  have exponent : -(F.width n : ℝ)*Real.logb 2 n/210 ≤ -(n : ℝ)/210 := by
    have h := mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (α := ℝ) (F.width n))
    linarith
  have compare : (2 : ℝ)^(-(F.width n : ℝ)*Real.logb 2 n/210) ≤ Real.exp (-(a*n)) := by
    calc
      _ ≤ (2 : ℝ)^(-(n : ℝ)/210) := Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp [a]; ring
  have h := (eventual normal i).trans (ENNReal.ofReal_le_ofReal compare)
  rw [← RecordedBindingBound.rate_toReal I f n normal i]
  rw [neg_mul] at small
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    ENNReal.ofReal_ne_top).mpr h).trans small.le

/-- Separately allocate the negligible/repaired terms in the fixed-length
bound. The same outside mass occurs under the square root and in repair. -/
theorem allocated_budget {δ W tail collision slots sampling pair second repair : ℝ}
    (pos : 0 < δ) (δle : δ ≤ 1) (w : 0 ≤ W)
    (tailBound : tail ≤ δ/8) (collisionBound : collision ≤ δ^2/2)
    (slotBound : slots ≤ δ^2/8)
    (samplingBound : sampling ≤ δ^2/(64*(W+1)))
    (pairBound : pair ≤ δ^2/(64*(W+1)))
    (secondBound : second ≤ δ^2/(64*(W+1)))
    (repairBound : repair ≤ δ/16) :
    tail + Real.sqrt (collision+(slots+(sampling+pair+second))/2)/2 +
        2*(repair+W*(sampling+pair+second)) < δ := by
  have den : 0 < 64*(W+1) := by positivity
  have outside : sampling+pair+second ≤ 3*(δ^2/(64*(W+1))) := by linarith
  have denRoom : (64 : ℝ) ≤ 64*(W+1) := by linarith
  have basic := div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num : (0 : ℝ) < 64) denRoom
  have radicand : collision+(slots+(sampling+pair+second))/2 ≤ δ^2 := by
    linarith only [outside,basic,collisionBound,slotBound,sq_nonneg δ]
  have root : Real.sqrt (collision+(slots+(sampling+pair+second))/2) ≤ δ :=
    (Real.sqrt_le_sqrt radicand).trans_eq (Real.sqrt_sq pos.le)
  have cap : W*(sampling+pair+second) ≤ 3*δ^2/64 := by
    have ratio : W/(64*(W+1)) ≤ 1/64 := (div_le_iff₀ den).mpr (by ring_nf; linarith)
    calc
      _ ≤ W*(3*(δ^2/(64*(W+1)))) := mul_le_mul_of_nonneg_left outside w
      _ = (3*δ^2)*(W/(64*(W+1))) := by ring
      _ ≤ _ := by simpa only [div_eq_mul_inv,one_mul] using
        mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ 3*δ^2)
  have sq : δ^2 ≤ δ := by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr δle)]
  linarith

end
end OwfCommit.PublicModelAsymptotic
