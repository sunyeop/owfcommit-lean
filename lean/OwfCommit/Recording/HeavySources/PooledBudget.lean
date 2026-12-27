import OwfCommit.Binding.Reduction.PublicModelSchedule
import OwfCommit.Recording.Coverage.SourceBudget

/-! Choose the fingerprint width and inverse-polynomial floor for the
actual padded mixture of native CHV inverters. The same width is used at
every copy; its range has polynomial size. -/
namespace OwfCommit.HeavyPooledBudget

open Filter PublicHashKey PublicModelSchedule NativeSourceInversion
open scoped Classical
noncomputable section

open private OwfCommit.PublicModel.allocation OwfCommit.PublicModel.delta from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev G := OrderedPublic.publicCount I f
private abbrev R := OrderedPublic.repetitionCount I f
private abbrev W := trials I f
private abbrev T := stops I f

def threshold (n k : ℕ) := OwfCommit.PublicModel.allocation I f n k (W I f n k) / (T I f n k : ℝ)

theorem threshold_lower (k : ℕ) (hashWidth : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l) :
    ∃ a : ℕ, ∀ᶠ n in atTop, inversePower n a ≤ threshold I f n k / (R I f n : ℝ) := by
  obtain ⟨l,poly⟩ := PublicModelSchedule.polynomial I f hashWidth k
  refine ⟨(k+k)+(l+l+1),?_⟩
  filter_upwards [poly,eventually_ge_atTop 128] with n sizes hn
  let g : ℝ := G I f n
  let r : ℝ := R I f n
  let w : ℝ := W I f n k
  let t : ℝ := T I f n k
  let x : ℝ := ↑(n+1)
  have h₁ : g^2*r*w ≤ x^l := by dsimp only [g,r,w,x]; exact_mod_cast sizes.1
  have h₂ : t ≤ x^l := by dsimp only [t,x]; exact_mod_cast sizes.2.1
  have wg : 0 < W I f n k := by dsimp [W,trials,PendingSelection.padded]; positivity
  have wOne : 1 ≤ w := by dsimp only [w]; exact_mod_cast wg
  have gPos : 0 < g := by dsimp [g,G,OrderedPublic.publicCount,PendingSelection.padded]; positivity
  have rPos : 0 < r := by dsimp [r,R,OrderedPublic.repetitionCount,PendingSelection.padded]; positivity
  have tPos : 0 < t := by dsimp [t,T,stops,PendingSelection.padded]; positivity
  have xPos : 0 < x := by dsimp [x]; positivity
  have nBig : 128 ≤ x := by dsimp only [x]; exact_mod_cast hn.trans (Nat.le_succ n)
  have bound : g^2*(64*(w+1))*t*r ≤ x^(l+l+1) := calc
    _ ≤ (g^2*r*w)*t*128 := by
      have extra := mul_nonneg (sub_nonneg.mpr wOne) (mul_nonneg (mul_nonneg (sq_nonneg g) rPos.le) tPos.le)
      nlinarith only [extra]
    _ ≤ (x^l*x^l)*x := mul_le_mul (mul_le_mul h₁ h₂ tPos.le (by positivity)) nBig (by norm_num) (by positivity)
    _ = _ := by rw [pow_succ,pow_add]
  have both := mul_le_mul_of_nonneg_left bound (pow_nonneg xPos.le (k+k))
  change (x⁻¹)^((k+k)+(l+l+1)) ≤ (((x⁻¹)^k/g)^2/(64*(w+1)))/t/r
  rw [pow_add x⁻¹ (k+k),inv_pow,inv_pow,inv_pow,← mul_inv]
  rw [show (((x^k)⁻¹/g)^2/(64*(w+1)))/t/r =
    (x^(k+k)*(g^2*(64*(w+1))*t*r))⁻¹ by rw [pow_add]; field_simp]
  exact inv_anti₀ (by positivity) both

/-- Both parameters are fixed functions of the public length and the
chosen accuracy exponent. -/
def bits (n a : ℕ) (C : ℕ+) := Nat.clog 2 (2*SourceBudget.denominator n (d n) C*(n+1)^(2*a))

theorem calibration (k : ℕ) (C : ℕ → ℕ+)
    (hashWidth : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (imageWidth : ∃ c l : ℕ, ∀ᶠ n in atTop, d n ≤ c*(n+1)^l)
    (chvWidth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l) :
    ∃ a exponent widthDegree : ℕ, ∀ᶠ n in atTop,
      let τ := threshold I f n k / (R I f n : ℝ)
      let D := (SourceBudget.denominator n (d n) (C n) : ℝ)
      let range := 2^bits (d := d) n a (C n)
      range ≤ (n+1)^widthDegree ∧ inversePower n exponent ≤ τ^2/D - 1/(range : ℝ) := by
  obtain ⟨a,τFloor⟩ := threshold_lower I f k hashWidth
  obtain ⟨l,denom⟩ := SourceBudget.denominator_eventually_poly d C imageWidth chvWidth
  obtain ⟨g,range⟩ := SourceBudget.range_eventually_poly d C a imageWidth chvWidth
  refine ⟨a,2*a+l+1,g,?_⟩
  filter_upwards [τFloor,denom,range,eventually_ge_atTop 1] with n h dBound rBound hn
  refine ⟨rBound,?_⟩
  have e := SourceBudget.rangeBudget (d := d n) (C n) h
  have s := SourceBudget.floorBudget (C n) hn dBound h
  rw [SourceBudget.cast_denominator,← div_div]
  change inversePower n (2*a+l+1) ≤ _ - (1 : ℝ) /
    (recordingRange n a (SourceBudget.denominator n (d n) (C n)) : ℝ)
  linarith only [e,s]

end
end OwfCommit.HeavyPooledBudget
