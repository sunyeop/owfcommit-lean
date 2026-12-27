import OwfCommit.Extraction.SuccessBound.Events

/-! Converting branch norms to the physical one-switch game. The
uniform target is sampled at full width, independently of the public
prefix, and all comparisons use the identical sender and initial state. -/
namespace OwfCommit.ExtractionBoundComparison

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundPaths ExtractionBoundMass ExtractionBoundSums ExtractionBoundHonest
open ExtractionBoundScale ExtractionBoundVector ExtractionBoundSingle ExtractionBoundDouble
open ProverInstruments CHVPublicSchedule ExtractionBoundEvents CHVJointOutput CHVRelationGame
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {d q k r t : ℕ}

def noise (q : ℕ) : ℝ := (params.coin : ℝ) / q

theorem normalize (q : ℕ) (hu : noise q ≤ 1/2) (i : ℕ) :
    growth (noise q) ^ i = (zeta q ^ i)^2 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change _ = (Real.sqrt (growth (noise q)) ^ 2)^i
  rw [Real.sq_sqrt (growth_nonneg _ hu)]

variable (S : Sender d) (hp : 0 < noise q) (hu : noise q ≤ 1/2)
  (ι : Bits q ≃ Bits (k+r)) (ρ : State d) (T : Bits q → Transcript → Operator d)

def average (s : Fin (r+1)) : ℝ :=
  ∑ y : Bits q, ((PMF.uniformOfFintype (Bits q)) y).toReal *
    score (S.effect (noise q) hp hu k 0 (T y) r (Plan.fromChoice s) [] (ι y)) ρ.density

theorem full_sum (s : Fin (r+1)) :
    2^q * average S hp hu ι ρ T s =
      ∑ y : Bits q, score (S.effect (noise q) hp hu k 0 (T y) r (Plan.fromChoice s)
        [] (ι y)) ρ.density := by
  simp only [average,Finset.mul_sum,HeavyTransfer.uniform_bit_mass,← mul_assoc]
  rw [mul_one_div_cancel (by positivity : (2:ℝ)^q ≠ 0)]
  simp only [one_mul]

theorem total_targets (s : Bits k → Bits k → Bits k) (f : Family r k ℝ) :
    total f = ∑ y : Bits q, restrict s (ι y) f := by
  rw [total_by s]
  exact (ι.sum_comp (fun x => restrict s x f)).symm

theorem normal_total (E : Family r k (Operator d))
    (right : ∀ y τ v, lookup τ v = ι y → ∀ σ, σ.PosSemidef →
      (∑ u, score (E τ u v) σ) ≤ score (T y (finish [] τ)) σ) :
    total (fun τ u v => score (E τ u v)
      (push (normalPath S (noise q) hp hu [] τ v) ρ.density)) ≤
        2^q * average S hp hu ι ρ T 0 := by
  rw [full_sum,total_targets ι second]
  apply Finset.sum_le_sum
  intro y _
  exact normal_bound S (noise q) hp hu (T y) [] E (ι y) (right y) ρ.positive

theorem single_total (E : Family r k (Operator d))
    (left : ∀ y τ v σ, σ.PosSemidef →
      (∑ u, if lookup τ u = ι y then score (E τ u v) σ else 0) ≤ score (T y (finish [] τ)) σ)
    (j : Fin r) :
    total (fun τ u v => score (E τ u v)
      (push (singlePath S (noise q) hp hu [] τ u v j.val) ρ.density)) ≤
        2^(q+1) * average S hp hu ι ρ T j.succ := by
  rw [pow_succ, mul_comm ((2:ℝ)^q), mul_assoc, full_sum,Finset.mul_sum,
    total_targets ι ExtractionBoundSums.first]
  apply Finset.sum_le_sum
  intro y _
  exact single_bound S (noise q) hp hu (T y) [] E (ι y) j (left y) ρ.positive

theorem trace_total (k : ℕ) (j : Fin r) (i : ℕ) (hi : i < j.val) :
    total (r := r) (k := k) (fun τ u v =>
      (push (doublePath S (noise q) hp hu [] τ u v i j.val) ρ.density).trace.re) ≤
        4 * (zeta q ^ i)^2 := by
  have h := double_mass (k := k) S (noise q) hp hu [] j i hi ρ.positive
  rwa [ρ.normalized,Complex.one_re,mul_one,normalize q hu] at h

end
end OwfCommit.ExtractionBoundComparison
