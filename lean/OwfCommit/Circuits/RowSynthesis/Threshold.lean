import OwfCommit.Circuits.RowSynthesis.Decision
import OwfCommit.Circuits.RowSynthesis.Coin

/-! Arithmetic test for the Record mark. Squaring a nonnegative
comparison eliminates the real square root. Every intermediate integer
has polynomial unary size in the probe count, coin size and grid size. -/
namespace OwfCommit.RowSynthesisThreshold
open RowSynthesisMoments RowSynthesisDecision RowSynthesisCoin

/-- The trial number is one based. -/
def accept (D S n z m k : ℕ) : Bool :=
  decide (k*D ≤ m*S) && decide (k^2 * D * ((D-S)*n + 2*S*z) ≤ (m*S-k*D)^2*n)

noncomputable section
set_option maxHeartbeats 800000

private theorem square {u v x t : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (ht : 0 < t) :
    u * (1 + Real.sqrt x) ≤ v ↔
      u ≤ v ∧ u^2 * x * t ≤ (v-u)^2 * t := by
  have pos : 0 ≤ u * Real.sqrt x := by positivity
  rw [mul_le_mul_iff_left₀ ht,← Real.sq_sqrt hx,Real.sqrt_sq (Real.sqrt_nonneg _),← mul_pow]
  rw [mul_add,mul_one,add_comm,← le_sub_iff_add_le]
  exact ⟨fun h => ⟨sub_nonneg.mp (pos.trans h),pow_le_pow_left₀ pos h _⟩,
    fun h => (sq_le_sq₀ pos (sub_nonneg.mpr h.1)).mp h.2⟩

private theorem real_test {D S n z m k : ℝ} (hp : 0 < D) (hs : 0 ≤ S) (hi : S ≤ D)
    (hn : 0 < n) (hz : 0 ≤ z) (hk : 0 ≤ k) :
    k ≤ m*corr (S/D) ((2*z-n)/n) ↔
      k*D ≤ m*S ∧ k^2 * D * ((D-S)*n + 2*S*z) ≤ (m*S-k*D)^2*n := by
  let x := 1 + (S/D)*((2*z-n)/n)
  have e : x*n*D = (D-S)*n + 2*S*z := by
    dsimp [x]
    field_simp
    ring
  have hx : 0 ≤ x := by
    have h : 0 ≤ x*n*D := by
      rw [e]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) hn.le) (by positivity)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h hp) hn
  have eq : k ≤ m*corr (S/D) ((2*z-n)/n) ↔ k*D*(1+Real.sqrt x) ≤ m*S := by
    change k ≤ m*(S/D/(1+Real.sqrt x)) ↔ _
    field_simp
  have factors : (k*D)^2*x*n = k^2*D*((D-S)*n + 2*S*z) := by rw [← e]; ring
  rw [eq,square (by positivity) hx hn,factors]

theorem level_test {D S n : ℕ} (hp : 0 < D) (hi : S ≤ D) (hn : 0 < n)
    (m i : ℕ) (h : Bits n) :
    accept D S n (zeros h) m (i+1) = true ↔ i < level ((S:ℝ)/D) m h := by
  have hs : 0 ≤ (S:ℝ)/D := by positivity
  have he : (S:ℝ)/D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
  have pos := (corr_bounds hs he (average h)).1
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Nat.lt_iff_add_one_le,level,
    Nat.le_floor_iff (by positivity), average,tally,real_test (by positivity)
      (by positivity) (by exact_mod_cast hi) (by positivity) (by positivity) (by positivity)]
  by_cases h : (i+1)*D ≤ m*S
  · have h' : ((i+1:ℕ):ℝ)*D ≤ (m:ℝ)*S := by exact_mod_cast h
    have hsub : ((m*S-(i+1)*D:ℕ):ℝ) = (m:ℝ)*S - ((i+1:ℕ):ℝ)*D := by
      rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul]
    have hdiff : ((D-S:ℕ):ℝ) = (D:ℝ)-S := Nat.cast_sub hi
    rw [← hdiff,← hsub]
    exact_mod_cast Iff.rfl
  · have h' : ¬((i+1:ℕ):ℝ)*D ≤ (m:ℝ)*S := by exact_mod_cast h
    simp only [h,h',false_and]

def numerator (c : Coin) := c.total - 2*c.flips

theorem numerator_ratio (c : Coin) :
    (numerator c : ℝ)/c.total = 1 - 2*c.η := by
  have t := c.pos
  rw [numerator,Nat.cast_sub c.twice,Nat.cast_mul,Nat.cast_ofNat,Coin.η]
  field_simp

theorem coin_test (c : Coin) {n : ℕ} (hn : 0 < n) (m i : ℕ) (h : Bits n) :
    accept c.total (numerator c) n (zeros h) m (i+1) = true ↔
      i < level (1-2*c.η) m h := by
  rw [level_test c.pos (show numerator c ≤ c.total from Nat.sub_le ..) hn,numerator_ratio]

end
end OwfCommit.RowSynthesisThreshold
