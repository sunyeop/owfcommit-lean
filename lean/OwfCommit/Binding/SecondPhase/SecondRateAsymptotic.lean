import OwfCommit.Binding.SecondPhase.SecondRootCount
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The exponential decay of the manuscript's second-phase bound,
uniformly in the root width. -/
namespace OwfCommit.SecondRateAsymptotic

open Filter NativeHonestTree
noncomputable section

private theorem prefactor_le (N k : ℕ) :
    (52 : ℝ) * ((7*N*k : ℕ) : ℝ)^4 ≤ (2 : ℝ)^(17+4*N+4*k : ℕ) := by
  have width : (N : ℝ) ≤ (2 : ℝ)^N := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)) (n := N)).le
  have child : (k : ℝ) ≤ (2 : ℝ)^k := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)) (n := k)).le
  calc
    _ = (52*7^4 : ℝ) * ((N : ℝ)^4 * (k : ℝ)^4) := by push_cast; ring
    _ ≤ (2 : ℝ)^17 * (((2 : ℝ)^N)^4 * (((2 : ℝ)^k)^4)) := by
      apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) width _) (pow_le_pow_left₀ (by positivity) child _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1
      omega

/-- The actual polynomial prefactor is absorbed in the exponential
uniformly for all root and child widths at least 1680. -/
theorem manuscriptRate_le_pow {N k : ℕ} (wide : 1680 ≤ N) (large : 1680 ≤ k) :
    SecondPhaseRawCut.manuscriptRate N k 52 (7*N*k) ≤
      (2 : ℝ)^(-(N : ℝ)*(k : ℝ)/210) := by
  let exponent := ((6 : ℝ)*N+1-k-(N : ℝ)*k/42)/2
  have width : (1680 : ℝ) ≤ N := by exact_mod_cast wide
  have child : (1680 : ℝ) ≤ k := by exact_mod_cast large
  have product_width := mul_le_mul_of_nonneg_left child (Nat.cast_nonneg (α := ℝ) N)
  have product_child := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) k)
  calc
    _ ≤ (52 : ℝ) * ((7*N*k : ℕ) : ℝ)^4 * (2 : ℝ)^exponent := min_le_right _ _
    _ ≤ (2 : ℝ)^(17+4*N+4*k : ℕ) * (2 : ℝ)^exponent :=
      mul_le_mul_of_nonneg_right (prefactor_le N k) (by positivity)
    _ = (2 : ℝ)^(((17+4*N+4*k : ℕ) : ℝ)+exponent) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp only [exponent]
      push_cast
      linarith only [width,child,product_width,product_child]

/-- No bound on the growth of the root width is needed. -/
theorem manuscriptRate_le_log {n N : ℕ} (positive : 0 < n) (wide : 1680 ≤ N) :
    SecondPhaseRawCut.manuscriptRate N (ThresholdParameters.k n) 52 (7*N*ThresholdParameters.k n) ≤
      (2 : ℝ)^(-(N : ℝ)*Real.logb 2 n/210) := by
  have room : n ≤ 2^ThresholdParameters.k n :=
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (le_max_right 1680 _))
  have real_room : (n : ℝ) ≤ (2 : ℝ)^ThresholdParameters.k n := by exact_mod_cast room
  rw [← Real.rpow_natCast] at real_room
  have logarithm : Real.logb 2 n ≤ (ThresholdParameters.k n : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast positive : (0 : ℝ) < n)).mpr real_room
  apply (manuscriptRate_le_pow wide (ThresholdParameters.k_min n)).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have scaled := mul_le_mul_of_nonneg_left logarithm (Nat.cast_nonneg (α := ℝ) N)
  linarith only [scaled]

/-- One security-length threshold works simultaneously for every allowed
root width, even when that width grows superpolynomially. -/
theorem eventually_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      SecondPhaseRawCut.manuscriptRate N (ThresholdParameters.k n) 52 (7*N*ThresholdParameters.k n) ≤
        (2 : ℝ)^(-(N : ℝ)*Real.logb 2 n/210) := by
  filter_upwards [eventually_ge_atTop (1680 : ℕ)] with n large N width
  exact manuscriptRate_le_log (by omega) (large.trans width)

section Native

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))

/-- The number of label bits is exactly the manuscript's `Q(N*k)`. -/
theorem root_label_width :
    (SecondRootBudget.root K f n normal i).outputWidth +
      (SecondRootBudget.root K f n normal i).challenges = 7*F.width n*ThresholdParameters.k n := by
  let N := SecondRootBudget.arity (F := F) n
  have size : N = F.width n := ProtocolGrid.rootWidth ((ProtocolGrid.normal_iff K f n).mp normal)
  have fit := (SecondRootBudget.root K f n normal i).outputFit
  change N < 7*(N*ThresholdParameters.k n) at fit
  change N + (7*(N*ThresholdParameters.k n)-N) = 7*F.width n*ThresholdParameters.k n
  rw [Nat.add_sub_of_le fit.le,size]
  exact (Nat.mul_assoc 7 (F.width n) (ThresholdParameters.k n)).symm

theorem native_le_log (large : 1680 ≤ n) :
    SecondRootCount.rate K f n normal i ≤
      ENNReal.ofReal ((2 : ℝ)^(-(F.width n : ℝ)*Real.logb 2 n/210)) := by
  unfold SecondRootCount.rate
  rw [root_label_width K f n normal i]
  change ENNReal.ofReal (SecondPhaseRawCut.manuscriptRate (SecondRootBudget.arity (F := F) n)
    (ThresholdParameters.k n) 52 (7*F.width n*ThresholdParameters.k n)) ≤ _
  have size : SecondRootBudget.arity (F := F) n = F.width n :=
    ProtocolGrid.rootWidth ((ProtocolGrid.normal_iff K f n).mp normal)
  rw [size]
  exact ENNReal.ofReal_le_ofReal (manuscriptRate_le_log (by omega) (large.trans (F.width_ge n)))

omit n normal i in
/-- The actual rate estimate holds eventually at every normal copy. -/
theorem eventually_native :
    ∀ᶠ n : ℕ in atTop, ∀ (normal : (ProtocolGrid.schedule K f).normal n = true)
      (i : Fin ((ProtocolGrid.schedule K f).copies.count n)),
      SecondRootCount.rate K f n normal i ≤
        ENNReal.ofReal ((2 : ℝ)^(-(F.width n : ℝ)*Real.logb 2 n/210)) := by
  filter_upwards [eventually_ge_atTop (1680 : ℕ)] with n large normal i
  exact native_le_log K f n normal i large

end Native
end
end OwfCommit.SecondRateAsymptotic
