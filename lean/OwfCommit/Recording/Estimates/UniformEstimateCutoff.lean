import OwfCommit.Recording.HeavySources.InstalledEstimate

/-! An explicit polynomial choice of the scored and cleanup lengths for
the finite native estimator at the scheduled inverse tolerance. -/
namespace OwfCommit.UniformEstimateCutoff

open PublicRepairSchedule (η δ)
open PublicHashKey
noncomputable section

open private OwfCommit.PublicModel.G OwfCommit.PublicModel.s from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.PublicRepairSchedule.cutoff_pos from OwfCommit.Binding.Reduction.PublicRepairSchedule

/-- `workEstimator` takes one less than the number of scored pairs. -/
def pairs (N : ℕ) : ℕ := 32*N^4-1

theorem pairs_add_one (N : ℕ) (positive : 0 < N) : pairs N+1 = 32*N^4 := by
  have size : 0 < 32*N^4 := by positivity
  exact Nat.sub_add_cancel size

private theorem real_denominator (N : ℕ) :
    (η N)^2 = (1 : ℝ)/(N : ℝ)^2 := by
  unfold η
  simp [one_div]

/-- The two-sided Hoeffding envelope for one `2t`-bit scored history
at the per-estimate raw tolerance `η/4`. -/
theorem scored (N : ℕ) (positive : 0 < N) :
    2 * Real.exp (-(2 * (2*(pairs N+1 : ℕ) : ℝ) * (η N/4)^2)) ≤ δ N/4 := by
  have pos : (0 : ℝ) < N := by exact_mod_cast positive
  have square : (0 : ℝ) < (N : ℝ)^2 := sq_pos_of_pos pos
  have exponent : 2 * (2 * (pairs N+1 : ℕ) : ℝ) * (η N/4)^2 = 8*(N : ℝ)^2 := by
    rw [pairs_add_one N positive]
    unfold η
    push_cast
    field_simp
    ring
  rw [exponent, Real.exp_neg, δ, real_denominator]
  have big : 8*(N : ℝ)^2 ≤ Real.exp (8*(N : ℝ)^2) := by
    linarith only [Real.add_one_le_exp (8*(N : ℝ)^2)]
  have reciprocal : (Real.exp (8*(N : ℝ)^2))⁻¹ ≤ (8*(N : ℝ)^2)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 big
  refine (mul_le_mul_of_nonneg_left reciprocal (by norm_num)).trans_eq ?_
  field_simp
  ring

/-- The bounded restore phase has enough pairs for the CMSZ geometric
envelope with one-pair failure factor `5/8`. -/
theorem cleanup (N : ℕ) (positive : 0 < N) : (5/8 : ℝ)^(pairs N+1) ≤ δ N/2 := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast positive
  have pos : (0 : ℝ) < N := by exact_mod_cast positive
  have enough : 2*(N : ℝ)^2 ≤ (8/5 : ℝ)^(pairs N+1) := by
    have sum := one_add_mul_le_pow (R := ℝ) (a := 3/5) (by norm_num) (pairs N+1)
    norm_num at sum
    refine le_trans ?_ sum
    have cast_eq : (pairs N : ℝ)+1 = 32*(N : ℝ)^4 := by exact_mod_cast pairs_add_one N positive
    rw [cast_eq]
    nlinarith only [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.mpr
      (one_le_pow₀ one (n := 2))), sq_nonneg (N : ℝ)]
  have inverse := (inv_le_inv₀ (a := (8/5 : ℝ)^(pairs N+1)) (b := 2*(N : ℝ)^2)
    (by positivity) (by positivity)).2 enough
  rw [← inv_pow, show (8/5 : ℝ)⁻¹ = 5/8 by norm_num] at inverse
  refine inverse.trans_eq ?_
  rw [δ, real_denominator]
  field_simp

/-- The two scored histories and possible cleanup failure fit the
scheduled repeat-estimate allowance. -/
theorem total (N : ℕ) (positive : 0 < N) :
    2 * (2 * Real.exp (-(2 * (2*(pairs N+1 : ℕ) : ℝ) * (η N/4)^2))) +
      (5/8 : ℝ)^(pairs N+1) ≤ δ N := by
  calc
    _ ≤ 2*(δ N/4) + δ N/2 := add_le_add
      (mul_le_mul_of_nonneg_left (scored N positive) (by norm_num)) (cleanup N positive)
    _ = δ N := by ring

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {n : ℕ}
  {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (Q : PublicModel.Recorder I f n normal sign)

/-- The public recorder always supplies a strictly positive precision
cutoff, independently of its estimate and repair fields. -/
theorem native_positive (k : ℕ) : 0 < PublicRepairSchedule.nativeCutoff Q k := by
  unfold PublicRepairSchedule.nativeCutoff
  apply OwfCommit.PublicRepairSchedule.cutoff_pos
  · unfold OwfCommit.PublicModel.G OrderedPublic.publicCount PendingSelection.padded
    positivity
  · unfold OwfCommit.PublicModel.s
    positivity

/-- The finite scorer and restore lengths at the recorder's own cutoff. -/
abbrev nativePairs (k : ℕ) := pairs (PublicRepairSchedule.nativeCutoff Q k)

end
end OwfCommit.UniformEstimateCutoff
