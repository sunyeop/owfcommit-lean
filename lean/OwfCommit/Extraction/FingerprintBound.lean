import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# False positives in the fingerprint test

Fix a light opening before drawing the fingerprint seed. A union bound over the heavy values
in its bucket bounds the total false positive mass by the mean bucket size divided by the
fingerprint range size.
-/
namespace OwfCommit

noncomputable section
open scoped BigOperators

/-- A uniform two-universal fingerprint, with an explicit distribution on
    seeds. The opening's classical value is fixed before this seed is drawn. -/
structure FingerprintExperiment (range : ℕ) where
  values : ℕ
  seeds : ℕ
  seedMass : Fin seeds → ℝ
  nonneg : ∀ s, 0 ≤ seedMass s
  normalized : ∑ s, seedMass s = 1
  hash : Fin seeds → Fin values → Fin range
  universal : ∀ y z, y ≠ z →
    (∑ s, if hash s y = hash s z then seedMass s else 0) ≤ 1 / (range : ℝ)

namespace FingerprintExperiment

/-- Averaged over a uniform tag, a fixed public hash distributes the full
    cardinality of the heavy set among its buckets (Section 6). -/
theorem uniform_mean_bucket {α : Type*} {tags : ℕ} (heavy : Finset α) (tag : α → Fin tags) :
    (∑ a, ((heavy.filter (fun y => tag y = a)).card : ℝ)) / (tags : ℝ) =
      heavy.card / (tags : ℝ) := by
  have hc : heavy.card = ∑ a, (heavy.filter (fun y => tag y = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [← Nat.cast_sum, ← hc]

def positive {r : ℕ} (F : FingerprintExperiment r) (bucket : Finset (Fin F.values))
    (y : Fin F.values) : ℝ :=
  ∑ s, if F.hash s y ∈ bucket.image (F.hash s) then F.seedMass s else 0

/-- A fixed light opening can be mistaken for any of the heavy values in a
    target's bucket. Different hash-collision events may overlap. -/
theorem positive_le {r : ℕ} (F : FingerprintExperiment r)
    (bucket : Finset (Fin F.values)) {y : Fin F.values} (hy : y ∉ bucket) :
    F.positive bucket y ≤ bucket.card / (r : ℝ) := by
  classical
  unfold positive
  calc
    _ ≤ ∑ s, ∑ z ∈ bucket, if F.hash s y = F.hash s z then F.seedMass s else 0 := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs with hit
      · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hit
        have h := Finset.single_le_sum (f := fun z =>
            if F.hash s y = F.hash s z then F.seedMass s else 0)
          (fun _ _ => by split_ifs <;> simp [F.nonneg]) hz
        simpa [he.symm] using h
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [F.nonneg]
    _ = ∑ z ∈ bucket, ∑ s, if F.hash s y = F.hash s z then F.seedMass s else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _z ∈ bucket, 1 / (r : ℝ) := by
      exact Finset.sum_le_sum fun z hz => F.universal y z (fun eq => hy (eq ▸ hz))
    _ = _ := by simp [div_eq_mul_inv]

end FingerprintExperiment

/-- Public contexts include the uniform IH target. The opening mass is the
    unconditional weight, given that context, of each measured *light* value
    reaching either terminal branch, immediately before its fresh seed. -/
structure FingerprintBudget (range : ℕ) (bucketBound : ℝ) where
  test : FingerprintExperiment range
  contexts : ℕ
  weight : Fin contexts → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  bucket : Fin contexts → Finset (Fin test.values)
  meanBucket : ∑ v, weight v * (bucket v).card ≤ bucketBound
  opening : Fin contexts → Fin test.values → ℝ
  opening_nonneg : ∀ v y, 0 ≤ opening v y
  light : ∀ v y, y ∈ bucket v → opening v y = 0
  mass_le_one : ∀ v, ∑ y, opening v y ≤ 1

namespace FingerprintBudget

def falsePositive {r : ℕ} {L : ℝ} (F : FingerprintBudget r L) : ℝ :=
  ∑ v, F.weight v * ∑ y, F.opening v y * F.test.positive (F.bucket v) y

theorem bound {r : ℕ} {L : ℝ} (F : FingerprintBudget r L) :
    F.falsePositive ≤ L / (r : ℝ) := by
  have localBound (v : Fin F.contexts) :
      (∑ y, F.opening v y * F.test.positive (F.bucket v) y) ≤ (F.bucket v).card / (r : ℝ) := by
    calc
      _ ≤ ∑ y, F.opening v y * ((F.bucket v).card / (r : ℝ)) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : y ∈ F.bucket v
        · simp [F.light v y hy]
        · exact mul_le_mul_of_nonneg_left (F.test.positive_le _ hy) (F.opening_nonneg v y)
      _ = (∑ y, F.opening v y) * ((F.bucket v).card / (r : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ 1 * ((F.bucket v).card / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (F.mass_le_one v) (by positivity)
      _ = _ := one_mul _
  calc
    F.falsePositive ≤ ∑ v, F.weight v * ((F.bucket v).card / (r : ℝ)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (localBound v) (F.weight_nonneg v)
    _ = (∑ v, F.weight v * (F.bucket v).card) / (r : ℝ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right F.meanBucket (by positivity)

end FingerprintBudget
end
end OwfCommit
