import V19HeavyPooledBudget

/-! A single rational cutoff and a public fingerprint width give a
polynomial inversion floor for the per-copy CHV extraction. -/
namespace OwfCommit.V19FixedCHVBudget

open Filter NativeSourceInversion V19PublicKey
noncomputable section

/-- Exact rational threshold, shared by every selected copy. -/
def epsilonQ (n a : ℕ) : ℚ := 1 / (2 * ((n+1 : ℚ)^a))

theorem epsilon_cast (n a : ℕ) : (epsilonQ n a : ℝ) = inversePower n a / 2 := by
  unfold epsilonQ inversePower
  push_cast
  rw [inv_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem epsilon_pos (n a : ℕ) : 0 < epsilonQ n a := by
  unfold epsilonQ
  positivity

private theorem power_pos (n a : ℕ) : 0 < inversePower n a := by
  unfold inversePower
  positivity

private theorem power_add (n a b : ℕ) :
    inversePower n (a+b) = inversePower n a * inversePower n b := by
  unfold inversePower
  rw [pow_add]

private theorem power_le_half_pow {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    inversePower n a ≤ ((2 : ℝ)⁻¹)^a := by
  have ordered : (2 : ℝ) ≤ (↑(n+1) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ordered) a

/-- The public cutoff is itself inverse polynomial. -/
theorem epsilon_lower {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    inversePower n (a+1) ≤ (epsilonQ n a : ℝ) := by
  rw [epsilon_cast, power_add, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using power_le_half_pow hn 1)
    (power_pos n a).le

/-- Reciprocal sample cap of the same fixed rational threshold. -/
theorem epsilon_reciprocal (n a : ℕ) :
    (epsilonQ n a)⁻¹ = 2 * ((n+1 : ℚ)^a) := by
  rw [epsilonQ, one_div, inv_inv]

/-- The public selector uses the same power-of-two width as the source
schedule, with its inverse-power parameter increased by two. -/
def range (d : ℕ → ℕ) (n a : ℕ) (C : ℕ+) : ℕ :=
  2^V19HeavyPooledBudget.bits (d := d) n (a+2) C

theorem range_pos (d : ℕ → ℕ) (n a : ℕ) (C : ℕ+) : 0 < range d n a C := by
  unfold range
  positivity

/-- Paying the fingerprint false-positive term leaves half the per-copy
quadratic guarantee at the fixed cutoff. -/
theorem fingerprint_budget (d : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℕ) (C : ℕ+) :
    let r := inversePower n a
    let ε : ℝ := epsilonQ n a
    let D : ℝ := V19SourceBudget.denominator n (d n) C
    r^2/(8*D) ≤ ε^2/D - 1/(range d n a C : ℝ) := by
  let r := inversePower n a
  let D : ℝ := V19SourceBudget.denominator n (d n) C
  have dPos : 0 < D := by
    dsimp only [D]
    exact_mod_cast V19SourceBudget.denominator_pos n (d n) C
  have eps : inversePower n (a+2) ≤ r/2 := by
    rw [power_add, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (power_pos n a).le
    exact (power_le_half_pow hn 2).trans (by norm_num)
  have fp : 1/(range d n a C : ℝ) ≤ (r/2)^2/D/2 :=
    recordingRange_budget (n := n) (k := a+2) dPos le_rfl eps
  have half : r^2/(8*D) = (r/2)^2/D/2 := by
    field_simp
    ring
  change r^2/(8*D) ≤ (epsilonQ n a : ℝ)^2/D - _
  rw [epsilon_cast, half]
  linarith only [fp]

/-- The good-copy mass is at least (r/2). Multiplying its per-copy
guarantee gives an explicit inverse-power floor for the pool. -/
theorem floor_budget (d : ℕ → ℕ) {n l : ℕ} (hn : 1 ≤ n) (a : ℕ) (C : ℕ+)
    (poly : V19SourceBudget.denominator n (d n) C ≤ (n+1)^l) :
    let r := inversePower n a
    let ε : ℝ := epsilonQ n a
    let D : ℝ := V19SourceBudget.denominator n (d n) C
    inversePower n (3*a+l+4) ≤ (r/2)*(ε^2/D - 1/(range d n a C : ℝ)) := by
  let r := inversePower n a
  let D : ℝ := V19SourceBudget.denominator n (d n) C
  have dPos : 0 < D := by
    dsimp only [D]
    exact_mod_cast V19SourceBudget.denominator_pos n (d n) C
  have dBound : D ≤ (↑(n+1) : ℝ)^l := by
    dsimp only [D]
    exact_mod_cast poly
  have quadratic := floorBudget_of_polynomial hn dPos dBound (le_refl r)
  have eighth : inversePower n (a+3) ≤ r/8 := by
    rw [power_add, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (power_pos n a).le
    exact (power_le_half_pow hn 3).trans (by norm_num)
  calc
    inversePower n (3*a+l+4) =
        inversePower n (2*a+l+1) * inversePower n (a+3) := by
          rw [show 3*a+l+4 = (2*a+l+1)+(a+3) by omega, power_add]
    _ ≤ (r^2/D/2)*(r/8) :=
      mul_le_mul quadratic eighth (power_pos n (a+3)).le (by positivity)
    _ = (r/2)*(r^2/(8*D)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (fingerprint_budget d hn a C)
      (div_nonneg (power_pos n a).le (by norm_num))

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

/-- Hash, image, and CHV widths fix a single polynomial schedule for the
good-copy extraction over all sufficiently large lengths. -/
theorem calibration (k : ℕ) (C : ℕ → ℕ+)
    (hashWidth : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (imageWidth : ∃ c l : ℕ, ∀ᶠ n in atTop, d n ≤ c*(n+1)^l)
    (chvWidth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l) :
    ∃ a exponent widthDegree : ℕ, ∀ᶠ n in atTop,
      let r := inversePower n a
      let ε : ℝ := epsilonQ n a
      let τ := V19HeavyPooledBudget.threshold I f n k / V19OrderedPublic.repetitionCount I f n
      let D : ℝ := V19SourceBudget.denominator n (d n) (C n)
      let R := range d n a (C n)
      r ≤ τ ∧ 0 < ε ∧ inversePower n (a+1) ≤ ε ∧ R ≤ (n+1)^widthDegree ∧
        r^2/(8*D) ≤ ε^2/D - 1/(R : ℝ) ∧
        inversePower n exponent ≤ (r/2)*(ε^2/D - 1/(R : ℝ)) := by
  obtain ⟨a,τFloor⟩ := V19HeavyPooledBudget.threshold_lower I f k hashWidth
  obtain ⟨l,denom⟩ := V19SourceBudget.denominator_eventually_poly d C imageWidth chvWidth
  obtain ⟨g,rangePoly⟩ := V19SourceBudget.range_eventually_poly d C (a+2) imageWidth chvWidth
  refine ⟨a,3*a+l+4,g,?_⟩
  filter_upwards [τFloor,denom,rangePoly,eventually_ge_atTop 1] with n ht hD hR hn
  exact ⟨ht,by exact_mod_cast epsilon_pos n a,epsilon_lower hn a,hR,
    fingerprint_budget d hn a (C n),floor_budget d hn a (C n) hD⟩

end
end OwfCommit.V19FixedCHVBudget
