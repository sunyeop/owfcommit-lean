import V19FixedCHVPooled
import SourceExtraction

/-! The public binding proof can use one CHV terminal for the entire
experiment or one per copy with an explicitly randomized inverter. -/
namespace OwfCommit.V19PublicModel

open V19PublicKey V19HeavyPooledInversion
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} (f : FunctionFamily d) (run : InverterLaw d) (n : ℕ)
  (pair threshold floor : ℝ)

/-- The certificate identifies the inverter on the original OWF challenge.
The pooled alternatives use public fair coins, including padded aborts. -/
inductive Extraction : Prop where
  | terminal (certificate : SourceExtractionAt (f n) (run n) pair threshold floor)
  | pooled {F : NativeTargetHash.Family} (I : Index F)
      (read : (m : ℕ) → V19HeavyPooledInversion.Local I f m)
      (p : Fin ((V19Grid.schedule I.wire f).componentsPred n + 1) →
        Fin ((V19Grid.schedule I.wire f).repetitionsPred n + 1) → ℝ)
      (same : pair = V19OrderedPublic.forcedAverage I f n p) (D loss : ℝ)
      (denom : 0 < D) (error : 0 ≤ loss) (positive : 0 ≤ threshold)
      (localBound : ∀ c j, p c j ^ 2 / D - loss ≤
        (V19HeavyPooledInversion.experiment (f n) (read n c j) true).toReal)
      (implements : run n = V19HeavyPooledInversion.pooled I f read n)
      (budget : floor ≤ (threshold / (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / D - loss)

  | fixed {F : NativeTargetHash.Family} (I : Index F)
      (read : (m : ℕ) → V19HeavyPooledInversion.Local I f m)
      (p : Fin ((V19Grid.schedule I.wire f).componentsPred n + 1) →
        Fin ((V19Grid.schedule I.wire f).repetitionsPred n + 1) → ℝ)
      (same : pair = V19OrderedPublic.forcedAverage I f n p) (ε gain : ℝ)
      (positive : 0 ≤ gain) (upper : ∀ c j, p c j ≤ 1)
      (onGood : ∀ c j, ε < p c j → gain ≤ (V19HeavyPooledInversion.experiment (f n) (read n c j) true).toReal)
      (implements : run n = V19HeavyPooledInversion.pooled I f read n)
      (cutoff : 2*ε ≤ threshold / (V19OrderedPublic.repetitionCount I f n : ℝ)) (budget : floor ≤ ε*gain)

variable {f run n pair threshold floor}

theorem Extraction.lower (q : Extraction f run n pair threshold floor) (large : threshold ≤ pair) :
    floor ≤ (inversionProbability f run n).toReal := by
  cases q with
  | terminal e => exact e.lower large
  | pooled I read p same D loss denom error positive localBound implements budget =>
    obtain rfl := same
    have b := V19HeavyPooledInversion.lower I f read n p D loss denom error localBound
    have rep : 0 < (V19OrderedPublic.repetitionCount I f n : ℝ) := by
      dsimp [V19OrderedPublic.repetitionCount,V19PendingSelection.padded]; positivity
    have lift := pow_le_pow_left₀ (div_nonneg positive rep.le) (div_le_div_of_nonneg_right large rep.le) 2
    have actual : inversionProbability f run n = inversionProbability f (V19HeavyPooledInversion.pooled I f read) n := by
      unfold inversionProbability
      rw [implements]
    rw [actual]
    exact (budget.trans (sub_le_sub_right (div_le_div_of_nonneg_right lift denom.le) loss)).trans b

  | fixed I read p same ε gain positive upper onGood implements cutoff budget =>
    obtain rfl := same
    have rep : 0 ≤ (V19OrderedPublic.repetitionCount I f n : ℝ) := Nat.cast_nonneg _
    have h := V19FixedCHVPooled.lower I f read n p ε gain positive upper onGood
      (cutoff.trans (div_le_div_of_nonneg_right large rep))
    have law : inversionProbability f run n = inversionProbability f (V19HeavyPooledInversion.pooled I f read) n := by
      unfold inversionProbability
      rw [implements]
    exact budget.trans (h.trans_eq (congrArg ENNReal.toReal law.symm))

end
end OwfCommit.V19PublicModel

