import V19HeavyPooledInversion

/-! Averaging a fixed public CHV threshold over the native fair-bit
selector. Each padded abort position has zero inversion success. -/
namespace OwfCommit.V19FixedCHVPooled

open V19PendingSelection V19PublicKey
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev grid := V19Grid.schedule I.wire f
private abbrev Component (n : ℕ) := Fin ((grid I f).componentsPred n + 1)
private abbrev Repetition (n : ℕ) := Fin ((grid I f).repetitionsPred n + 1)

/-- Above a nonnegative fixed threshold, charge the excess of the padded
pair average against the actual success of the pooled inverter. -/
theorem excess_le (read : (n : ℕ) → V19HeavyPooledInversion.Local I f n)
    (n : ℕ) (p : Component I f n → Repetition I f n → ℝ) (ε goodGain : ℝ)
    (threshold_nonneg : 0 ≤ ε) (gain_nonneg : 0 ≤ goodGain)
    (upper : ∀ c j, p c j ≤ 1)
    (on_good : ∀ c j, ε < p c j →
      goodGain ≤ (V19HeavyPooledInversion.experiment (f n) (read n c j) true).toReal) :
    (V19OrderedPublic.forcedAverage I f n p / (V19OrderedPublic.repetitionCount I f n : ℝ) - ε) *
        goodGain ≤ (inversionProbability f (V19HeavyPooledInversion.pooled I f read) n).toReal := by
  let count : ℝ := (V19OrderedPublic.publicCount I f n : ℝ) * V19OrderedPublic.repetitionCount I f n
  let X := Component I f n × Repetition I f n
  let score : X → ℝ := fun x => p x.1 x.2
  let success : X → ℝ := fun x => (V19HeavyPooledInversion.experiment (f n) (read n x.1 x.2) true).toReal
  have count_pos : 0 < count := by
    dsimp [count,V19OrderedPublic.publicCount,V19OrderedPublic.repetitionCount,padded]
    positivity
  have count_le : (Fintype.card X : ℝ) ≤ count := by
    change (Fintype.card (Component I f n × Repetition I f n) : ℝ) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    dsimp only [count,V19OrderedPublic.publicCount,V19OrderedPublic.repetitionCount]
    exact_mod_cast Nat.mul_le_mul (le_padded ((grid I f).componentsPred n + 1))
      (le_padded ((grid I f).repetitionsPred n + 1))
  have pointwise (x : X) : (score x - ε) * goodGain ≤ success x := by
    by_cases good : ε < score x
    · exact (mul_le_mul_of_nonneg_right
        (show score x - ε ≤ 1 by
          change p x.1 x.2 - ε ≤ 1
          linarith only [upper x.1 x.2,threshold_nonneg]) gain_nonneg).trans
          (by simpa only [one_mul] using on_good x.1 x.2 good)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt good)) gain_nonneg).trans
        ENNReal.toReal_nonneg
  have sum_le : ((∑ x, score x) - (Fintype.card X : ℝ) * ε) * goodGain ≤ ∑ x, success x := by
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => pointwise x)
    simpa only [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using total
  have mean : V19OrderedPublic.forcedAverage I f n p / (V19OrderedPublic.repetitionCount I f n : ℝ) =
      (∑ x, score x) / count := by
    rw [Fintype.sum_prod_type]
    exact div_div ..
  have mass : (∑ x, success x) =
      count * (inversionProbability f (V19HeavyPooledInversion.pooled I f read) n).toReal := by
    rw [Fintype.sum_prod_type]
    exact V19HeavyPooledInversion.mass I f read n
  rw [mean]
  calc
    _ = (((∑ x, score x) - count * ε) * goodGain) / count := by
      field_simp [count_pos.ne']
    _ ≤ (∑ x, success x) / count := by
      apply div_le_div_of_nonneg_right _ count_pos.le
      exact (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_right count_le threshold_nonneg) _) gain_nonneg).trans sum_le
    _ = _ := by rw [mass]; field_simp [count_pos.ne']

/-- A padded pair average of at least twice the public threshold certifies
success at least the threshold times the per-copy gain. -/
theorem lower (read : (n : ℕ) → V19HeavyPooledInversion.Local I f n)
    (n : ℕ) (p : Component I f n → Repetition I f n → ℝ) (ε goodGain : ℝ)
    (gain_nonneg : 0 ≤ goodGain) (upper : ∀ c j, p c j ≤ 1)
    (on_good : ∀ c j, ε < p c j →
      goodGain ≤ (V19HeavyPooledInversion.experiment (f n) (read n c j) true).toReal)
    (large : 2 * ε ≤
      V19OrderedPublic.forcedAverage I f n p / (V19OrderedPublic.repetitionCount I f n : ℝ)) :
    ε * goodGain ≤ (inversionProbability f (V19HeavyPooledInversion.pooled I f read) n).toReal := by
  by_cases threshold_nonneg : 0 ≤ ε
  · exact (mul_le_mul_of_nonneg_right (by linarith only [large]) gain_nonneg).trans
      (excess_le I f read n p ε goodGain threshold_nonneg gain_nonneg upper on_good)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge threshold_nonneg) gain_nonneg).trans ENNReal.toReal_nonneg

end
end OwfCommit.V19FixedCHVPooled
