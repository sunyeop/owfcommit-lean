import OwfCommit.Extraction.TreeSourceExtraction
import OwfCommit.Trees.ExchangeCost

/-!
If the image width and the CHV loss are polynomially bounded, so are the loss
denominator and the fingerprint range. An inverse-polynomial lower bound on `tau` then
yields an inverse-polynomial lower bound for the source extractor.
-/
namespace OwfCommit.SourceBudget

open Filter ThresholdParameters TreeSourceExtraction NativeSourceInversion
open scoped Classical ENNReal
noncomputable section

def denominator (n d : ℕ) (C : ℕ+) : ℕ :=
  (C : ℕ) * 2^output n 0 * (labelWidth n d)^2 * 2^(deficit n + heavySlack n)

theorem denominator_pos (n d : ℕ) (C : ℕ+) : 0 < denominator n d C := by
  unfold denominator
  have label : 0 < labelWidth n d := (output_pos n 0).trans_le (Nat.le_add_right ..)
  positivity

theorem cast_denominator (n d : ℕ) (C : ℕ+) : (denominator n d C : ℝ) =
    ((C : ℝ) * (2 : ℝ)^output n 0 * (labelWidth n d : ℝ)^2) * bucketBound n := by
  simp [denominator, bucketBound]

private theorem exponentialFactors : ∃ b : ℕ, ∀ᶠ n in atTop,
    2^output n 0 * 2^(deficit n + heavySlack n) ≤ (n+1)^b := by
  have unbounded (q : ℕ) : ∀ᶠ n in atTop, q ≤ depth n := by
    filter_upwards [eventually_gt_atTop (2^q)] with n hn
    exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 hn).le
  refine ⟨170,?_⟩
  filter_upwards [eventually_ge_atTop 1,unbounded 1680] with n hn hDepth
  have base : 2 ≤ n+1 := by omega
  have square : 2*(n+1) ≤ (n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ base
  have depthBound := (ExchangeCost.depth_power_bound n).trans square
  have localWidth : k n = depth n := by
    unfold k
    exact max_eq_right hDepth
  have exponent : output n 0 + (deficit n + heavySlack n) ≤ 10 + depth n * 80 := by
    simp only [output, deficit, heavySlack, Nat.sub_zero, localWidth]
    omega
  calc
    _ = 2^(output n 0 + (deficit n + heavySlack n)) := (pow_add _ _ _).symm
    _ ≤ 2^(10 + depth n * 80) := Nat.pow_le_pow_right (by decide) exponent
    _ = 2^10 * (2^depth n)^80 := by rw [pow_add, pow_mul]
    _ ≤ (n+1)^10 * ((n+1)^2)^80 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left base _) (Nat.pow_le_pow_left depthBound _)
    _ = _ := by rw [← pow_mul, ← pow_add]

private theorem unitCoefficient (u : ℕ → ℕ)
    (poly : ∃ B p : ℕ, ∀ᶠ n in atTop, u n ≤ B*(n+1)^p) :
    ∃ p : ℕ, ∀ᶠ n in atTop, u n ≤ (n+1)^p := by
  obtain ⟨B,p,old⟩ := poly
  refine ⟨p+1,?_⟩
  filter_upwards [old,eventually_ge_atTop B] with n h hB
  calc
    _ ≤ (n+1)*(n+1)^p := h.trans (Nat.mul_le_mul_right _ (hB.trans (Nat.le_succ n)))
    _ = _ := by rw [pow_succ, mul_comm]

private theorem label_bound {n d p : ℕ} (normal : output n 0 < n) (hd : d ≤ (n+1)^p) :
    labelWidth n d ≤ (n+1)^(max 1 p+3) := by
  have base : 2 ≤ n+1 := by have := output_pos n 0; omega
  have width : inputWidth n d ≤ (n+1)^max 1 p := by
    apply max_le
    · have h := Nat.pow_le_pow_right (by omega : 0 < n+1) (le_max_left 1 p)
      rw [pow_one] at h
      exact (Nat.le_succ n).trans h
    · exact hd.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 p))
  have seven : 7 ≤ (n+1)^3 := (by decide : 7 ≤ (2 : ℕ)^3).trans (Nat.pow_le_pow_left base _)
  rw [labelWidth_eq n d normal, pow_add, mul_comm]
  exact Nat.mul_le_mul width seven

/-- Polynomial image length and CHV constant give a polynomial upper bound
on the exact integer loss denominator. The bounds may hold eventually. -/
theorem denominator_eventually_poly (d : ℕ → ℕ) (C : ℕ → ℕ+)
    (imagePoly : ∃ B p : ℕ, ∀ᶠ n in atTop, d n ≤ B*(n+1)^p)
    (chvPoly : ∃ B p : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ B*(n+1)^p) :
    ∃ l : ℕ, ∀ᶠ n in atTop, denominator n (d n) (C n) ≤ (n+1)^l := by
  obtain ⟨p,hp⟩ := unitCoefficient d imagePoly
  obtain ⟨c,hc⟩ := unitCoefficient (fun n => C n) chvPoly
  obtain ⟨b,hb⟩ := exponentialFactors
  refine ⟨c+b+(max 1 p+3)*2,?_⟩
  filter_upwards [eventual_normal,hp,hc,hb] with n normal hImage hCHV hFactors
  calc
    _ = (C n : ℕ) * (2^output n 0 * 2^(deficit n + heavySlack n)) * (labelWidth n (d n))^2 := by
      unfold denominator
      ring
    _ ≤ (n+1)^c * (n+1)^b * ((n+1)^(max 1 p+3))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hCHV hFactors) (Nat.pow_le_pow_left (label_bound normal hImage) _)
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]

/-- The explicit fingerprint range also has polynomial cardinality. -/
theorem range_eventually_poly (d : ℕ → ℕ) (C : ℕ → ℕ+) (k : ℕ)
    (imagePoly : ∃ B p : ℕ, ∀ᶠ n in atTop, d n ≤ B*(n+1)^p)
    (chvPoly : ∃ B p : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ B*(n+1)^p) :
    ∃ l : ℕ, ∀ᶠ n in atTop, (recordingRange n k (denominator n (d n) (C n)) : ℕ) ≤ (n+1)^l := by
  obtain ⟨l,poly⟩ := denominator_eventually_poly d C imagePoly chvPoly
  refine ⟨l+2*k+2,?_⟩
  filter_upwards [eventually_ge_atTop 1,poly] with n hn hpoly
  exact recordingRange_bound (k := k) hn (denominator_pos n (d n) (C n)) hpoly

theorem rangeBudget {n d k : ℕ} (C : ℕ+) {tau : ℝ} (htau : inversePower n k ≤ tau) :
    (1 : ℝ) / recordingRange n k (denominator n d C) ≤
      (tau^2 / ((C : ℝ)*(2 : ℝ)^output n 0*(labelWidth n d : ℝ)^2) / bucketBound n)/2 := by
  have pos : (0 : ℝ) < denominator n d C := by exact_mod_cast denominator_pos n d C
  simpa only [cast_denominator, div_div] using recordingRange_budget pos le_rfl htau

theorem floorBudget {n d k l : ℕ} (C : ℕ+) {tau : ℝ} (hn : 1 ≤ n)
    (poly : denominator n d C ≤ (n+1)^l) (htau : inversePower n k ≤ tau) :
    inversePower n (2*k+l+1) ≤
      (tau^2 / ((C : ℝ)*(2 : ℝ)^output n 0*(labelWidth n d : ℝ)^2) / bucketBound n)/2 := by
  have pos : (0 : ℝ) < denominator n d C := by exact_mod_cast denominator_pos n d C
  have le : (denominator n d C : ℝ) ≤ (↑(n+1) : ℝ)^l := by exact_mod_cast poly
  simpa only [cast_denominator, div_div] using floorBudget_of_polynomial hn pos le htau

open RecorderArgument NativeSecurity NativeIHSource InteractiveHashing

/-- Use the scheduled fingerprint count and the polynomial bound on the loss denominator to
instantiate the range and probability bounds of the source extractor. -/
def ofProgramScheduled {n d contexts k l : ℕ} {K : Machines} {State : Type} {privateDimension : ℕ}
    {tau : ℝ} (cut : Fin contexts → Fin n) (law : PMF (Fin contexts)) (f : Bits n → Bits d)
    (normal : output n 0 < n) (fp : Fingerprints d K.fingerprints)
    (reindex : Fin (K.seedsPred+1) ≃ Fin fp.experiment.seeds)
    (readout : Readout cut law f fp) (terminal : TerminalWidths cut law f fp readout)
    (P : Program (Fin contexts) State d (pivots n d) (output n 0) K.T K.sites (K.paddedPred+1)
      privateDimension K.estimates (K.seedsPred+1) K.indices K.fingerprints)
    (coding : P.format = format cut law f normal fp reindex) (C : ℕ+)
    (chv : P.CHV law (family cut law f fp readout).terminal C)
    (range : (recordingRange n k (denominator n d C) : ℕ) ≤ K.fingerprints)
    (poly : denominator n d C ≤ (n+1)^l) (htau : inversePower n k ≤ tau) :
    SourceData K f (family cut law f fp readout).transfer.inverterLaw tau (inversePower n (2*k+l+1)) := by
  have hn : 1 ≤ n := by have := output_pos n 0; omega
  have realRange : (recordingRange n k (denominator n d C) : ℝ) ≤ K.fingerprints := by exact_mod_cast range
  have posNat : 0 < K.fingerprints := (PNat.pos _).trans_le range
  have ht : 0 < tau := lt_of_lt_of_le (by unfold inversePower; positivity) htau
  apply ofProgram cut law f normal fp reindex readout terminal P coding C chv posNat ht
  · exact (one_div_le_one_div_of_le (by positivity) realRange).trans (rangeBudget C htau)
  · exact floorBudget C hn poly htau

end
end OwfCommit.SourceBudget
