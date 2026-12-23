import V19MarkedMass
import V19PendingCollision

/-! Aggregating signed gaps over the mutually exclusive first-hit repetitions. -/
namespace OwfCommit.V19RecordingAggregate
open NativeSenderOpening V19PrivateStopping V19PublicKey V19RecordedRun V19InstrumentReflection
open RecorderInstrument V19SenderUnlisted
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
variable (D : Recording C) (choose : Predicate D (A I f) n) (active : Active (A I f) n)
  {W : ℕ} [NeZero W] (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))
variable (i : Fin ((A I f).copies.count n))
private abbrev μ := V19MarkedDraw.fair D (A I f) n R choose active slots i
private abbrev e := V19MarkedDraw.index D (A I f) n R choose active slots i
private abbrev one := V19PendingCollision.gap I f C R n i (μ I f C R n D choose active slots i)
  (e I f C R n D choose active slots i) negate
private abbrev m₁ := V19PendingCollision.verifiedMass I f C R n i (μ I f C R n D choose active slots i)
  (e I f C R n D choose active slots i) negate
private abbrev secondMean := V19MarkedSecond.average I f C R n D
  choose active slots i L negate positive

def retained : ℝ := one I f C R n D choose active slots negate i +
  secondMean I f C R n D choose active slots L negate positive i Measurement.gap

def collision : ℝ :=
  (V19PendingCollision.physical I f C R n i (μ I f C R n D choose active slots i) negate L dummy positive true).toReal

def fresh : ℝ := (((V19MarkedSecond.fresh I f C R n D
  choose active slots i L negate positive).map Option.isSome) true).toReal

private abbrev mass := V19MarkedMass.mean (μ I f C R n D choose active slots i)
  (e I f C R n D choose active slots i) (V19MarkedMass.mass I f C R n L negate positive i)

private theorem one_copy :
    4 * (retained I f C R n D choose active slots L negate positive i)^2 ≤
      mass I f C R n D choose active slots L negate positive i *
        ((W : ℝ) * collision I f C R n D choose active slots L negate positive dummy i +
          fresh I f C R n D choose active slots L negate positive i / 2) := by
  let g := one I f C R n D choose active slots negate i
  let h := secondMean I f C R n D choose active slots L negate positive i Measurement.gap
  let a := m₁ I f C R n D choose active slots negate i
  let b := secondMean I f C R n D choose active slots L negate positive i Measurement.verified
  let p := (W : ℝ)*collision I f C R n D choose active slots L negate positive dummy i
  let q := fresh I f C R n D choose active slots L negate positive i / 2
  have ab : mass I f C R n D choose active slots L negate positive i = a+b := by
    simp only [mass,V19MarkedMass.mean,V19MarkedMass.mass,a,V19PendingCollision.verifiedMass,b,
      V19MarkedSecond.average,mul_add,Finset.sum_add_distrib]
  have posA : 0 ≤ a := Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg
    (V19RecordedCollision.sector_nonneg I f C R n i negate _)
  have posB : 0 ≤ b := Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg
    (V19SenderUnlisted.row_bounds C L I.wire f R n i negate positive _ _).1
  have posP : 0 ≤ p := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have posQ : 0 ≤ q := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have firstBound : 4*g^2 ≤ a*p := by
    simpa only [p,collision,mul_assoc] using
      V19PendingCollision.weighted_collision I f C R n i _ (e I f C R n D choose active slots i) negate L dummy positive
        (fun _ _ _ h => V19MarkedDraw.fair_answered D (A I f) n R choose active slots i h)
  have secondBound : 4*h^2 ≤ b*q := V19MarkedSecond.gap_bound I f C R n
    D choose active slots i L negate positive
  have both := V19SenderCollision.weighted_square (fun _ : Bool => 1)
    (fun bit => if bit then g else h) (fun bit => if bit then a else b) (fun bit => if bit then p else q)
    (fun _ => zero_le_one) (fun bit => by cases bit <;> assumption)
    (fun bit => by cases bit <;> assumption) (fun bit => by cases bit <;> assumption)
  rw [ab]
  change 4*(g+h)^2 ≤ (a+b)*(p+q)
  simpa only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,one_mul] using both

variable {J : Type} [Fintype J] (copies : J ↪ Fin ((A I f).copies.count n))

/-- All gaps retain their original probability mass. The number of repetitions
does not multiply the sum of verification probabilities. -/
theorem sum_gap :
    4 * (∑ j, retained I f C R n D choose active slots L negate positive (copies j))^2 ≤
      (W : ℝ) * (∑ j, collision I f C R n D choose active slots L negate positive dummy (copies j)) +
        (∑ j, fresh I f C R n D choose active slots L negate positive (copies j)) / 2 := by
  let g := retained I f C R n D choose active slots L negate positive
  let m := mass I f C R n D choose active slots L negate positive
  let cost := fun i => (W : ℝ) * collision I f C R n D choose active slots L negate positive dummy i +
    fresh I f C R n D choose active slots L negate positive i / 2
  have pos (j : J) : 0 ≤ cost (copies j) := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (div_nonneg ENNReal.toReal_nonneg (by norm_num))
  have posM (j : J) : 0 ≤ m (copies j) := by
    unfold m mass V19MarkedMass.mean
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg ENNReal.toReal_nonneg
    unfold V19MarkedMass.mass
    exact add_nonneg (V19RecordedCollision.sector_nonneg I f C R n _ negate _)
      (V19SenderUnlisted.row_bounds C L I.wire f R n _ negate positive _ _).1
  have sum := V19SenderCollision.weighted_square (fun _ : J => 1) (g ∘ copies) (m ∘ copies) (cost ∘ copies)
    (fun _ => zero_le_one) posM
    pos (fun j => one_copy I f C R n D choose active slots L negate positive dummy (copies j))
  simp only [one_mul,Function.comp_apply] at sum
  have total : (∑ j, m (copies j)) ≤ 1 := V19MarkedMass.total I f C R n
    D choose active slots L negate positive copies
  apply (sum.trans (mul_le_mul_of_nonneg_right total (Finset.sum_nonneg fun j _ => pos j))).trans_eq
  simp only [one_mul,cost,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]

end
end OwfCommit.V19RecordingAggregate
