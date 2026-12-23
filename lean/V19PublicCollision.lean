import V19OperationalBound

/-! One native target game for the padded public component and repetition
selectors, and one square-root bound for the original public test. -/
namespace OwfCommit.V19PublicCollision

open CompilerTarget NativeSenderOpening V19PublicKey RecorderInstrument V19InstrumentReflection
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev R := V19Abort.rule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1

abbrev publicCount := V19PendingSelection.padded (J I f n)

variable {W : ℕ} [NeZero W] {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((A I f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n)))

/-- Carry the selected public component and its own native continuation memory. -/
abbrev Memory := Option (Σ c : Fin (J I f n), V19PendingSelection.Memory I f n c C plan decode (W := W))

variable (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))

/-- The public component, repetition, and saved slot are sampled before the
native key. Padding announces the dummy and stores a failure marker. -/
def first : PMF (Bits (F.width n) × Memory I f C n plan decode (W := W)) :=
  (V19PendingSelection.select (J I f n)).bind fun
    | none => PMF.pure (dummy,none)
    | some c => (V19PendingSelection.first I f n c C (R I f) plan decode dummy (W := W)).map
        fun out => (out.1,some ⟨c,out.2⟩)

/-- Pass the single native challenge key to the selected pending continuation. -/
def second (key : Index.Keys F n) (target : Bits (F.width n)) :
    Memory I f C n plan decode (W := W) → PMF (Option (Bits (F.width n)))
  | none => PMF.pure none
  | some ⟨c,m⟩ => V19PendingSelection.second I f n c C (R I f) plan decode negate L positive key target m

def experiment : PMF Bool :=
  (first I f C n plan decode dummy (W := W)).bind fun am =>
    (Index.keys F n).bind fun key =>
      (second I f C n plan decode L negate positive key am.1 am.2).map
        (accepts (F.shiftedHash n key) am.1)

private abbrev trial (c : Fin (J I f n)) :=
  V19PendingSelection.experiment I f n c C (R I f) plan decode dummy negate L positive (W := W)

theorem experiment_mixture : experiment I f C n plan decode L negate positive dummy (W := W) =
    V19PendingSelection.paddedTrial false (trial I f C n plan decode L negate positive dummy (W := W)) := by
  unfold experiment first V19PendingSelection.paddedTrial
  rw [PMF.bind_bind]
  congr 1
  funext position
  cases position with
  | none => simp [second,PMF.pure_bind,PMF.pure_map,accepts,PMF.bind_const]
  | some c => simp only [PMF.bind_map]; rfl

/-- The success probability at a real component has its exact padded weight. -/
theorem experiment_sum :
    (∑ c : Fin (J I f n), (V19PendingSelection.experiment I f n c C (R I f) plan decode dummy negate L positive
      (W := W) true).toReal) = (publicCount I f n : ℝ) *
        (experiment I f C n plan decode L negate positive dummy (W := W) true).toReal := by
  rw [experiment_mixture I f C n plan decode L negate positive dummy]
  exact V19PendingSelection.paddedTrial_mass false true (by decide) _

/-- Average the sum of forced fresh-word probabilities over the padded
public component sampler, without normalizing any pending or aborted path. -/
def forcedAverage : ℝ := (∑ c : Fin (J I f n), ∑ j : Fin (s I f n),
    V19OperationalBound.forcedSuccess I f C n plan decode L negate positive c (W := W) j) /
  (publicCount I f n : ℝ)

variable (normal : (A I f).normal n = true)

/-- The average signed change at the actual captures. Padding adds no loss. -/
def guessingAverage : ℝ := (∑ c : Fin (J I f n), ∑ j : Fin (s I f n),
    V19OperationalBound.guessingLoss I f C n plan decode negate normal c (W := W) j) /
  (publicCount I f n : ℝ)

private theorem mean_sqrt {N : ℕ} (q : Fin N → ℝ) (nonneg : ∀ i, 0 ≤ q i) :
    (∑ i, Real.sqrt (q i)) / (V19PendingSelection.padded N : ℝ) ≤
      Real.sqrt ((∑ i, q i) / (V19PendingSelection.padded N : ℝ)) := by
  let G : ℝ := V19PendingSelection.padded N
  have posG : 0 < G := by dsimp [G,V19PendingSelection.padded]; positivity
  have sumNonneg : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => nonneg i
  have fit : (N : ℝ) ≤ G := Nat.cast_le.mpr (V19PendingSelection.le_padded N)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
    (fun _ => 1) (fun i => Real.sqrt (q i))
  have cs' : (∑ i, Real.sqrt (q i)) ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ i, q i) := by
    simpa only [Real.sq_sqrt (nonneg _),one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] using cs
  have sq := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg (q i)) cs' 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt sumNonneg] at sq
  change (∑ i, Real.sqrt (q i)) / G ≤ Real.sqrt ((∑ i, q i) / G)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  calc
    _ ≤ G * (∑ i, q i) / G^2 := div_le_div_of_nonneg_right
      (sq.trans (mul_le_mul_of_nonneg_right fit sumNonneg)) (sq_nonneg _)
    _ = _ := by field_simp [ne_of_gt posG]

private def cost (c : Fin (J I f n)) : ℝ :=
  (V19PendingSelection.padded (s I f n) : ℝ) * W *
    V19FrozenBound.collision I f C (R I f) n c plan decode L negate positive dummy (W := W) +
      (∑ j, V19OperationalBound.forcedSuccess I f C n plan decode L negate positive c (W := W) j) / 2

private theorem cost_nonneg (c : Fin (J I f n)) :
    0 ≤ cost I f C n plan decode L negate positive dummy (W := W) c := by
  unfold cost
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by norm_num)

private theorem mean_cost :
    (∑ c, cost I f C n plan decode L negate positive dummy (W := W) c) / (publicCount I f n : ℝ) =
      (V19PendingSelection.padded (s I f n) : ℝ) * W *
        (experiment I f C n plan decode L negate positive dummy (W := W) true).toReal +
        forcedAverage I f C n plan decode L negate positive (W := W) / 2 := by
  have expanded : (∑ c, cost I f C n plan decode L negate positive dummy (W := W) c) =
      (V19PendingSelection.padded (s I f n) : ℝ) * W *
        (∑ c, (trial I f C n plan decode L negate positive dummy (W := W) c true).toReal) +
      (∑ c, ∑ j, V19OperationalBound.forcedSuccess I f C n plan decode L negate positive c (W := W) j) / 2 := by
    simp only [cost,V19FrozenBound.collision,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
  rw [expanded,experiment_sum I f C n plan decode L negate positive dummy,forcedAverage]
  have nonzero : (publicCount I f n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  field_simp [nonzero]

/-- The padded public test has one square-root bound with a single native
target adversary and the actual averaged signed physical capture losses. -/
theorem public_bound :
    (V19OperationalBound.publicTest I f C n negate normal false true).toReal -
      (V19OperationalBound.publicTest I f C n negate normal true true).toReal ≤
      (1/2 : ℝ)^(s I f n)/2 + Real.sqrt ((V19PendingSelection.padded (s I f n) : ℝ) * W *
        (experiment I f C n plan decode L negate positive dummy (W := W) true).toReal +
        forcedAverage I f C n plan decode L negate positive (W := W) / 2) / 2 +
        2 * guessingAverage I f C n plan decode negate normal (W := W) := by
  let G : ℝ := publicCount I f n
  let t : ℝ := (1/2 : ℝ)^(s I f n)/2
  let q := cost I f C n plan decode L negate positive dummy (W := W)
  let losses := guessingAverage I f C n plan decode negate normal (W := W)
  have h := V19OperationalBound.public_bound I f C n plan decode L negate positive dummy normal (W := W)
  have expanded : (∑ c, V19OperationalBound.componentBound I f C n plan decode L negate positive dummy normal
      c (W := W)) / G =
      (J I f n : ℝ)/G * t + ((∑ c, Real.sqrt (q c))/G)/2 + 2*losses := by
    have before : (∑ c, V19OperationalBound.componentBound I f C n plan decode L negate positive dummy normal
        c (W := W)) = (J I f n : ℝ)*t + (∑ c, Real.sqrt (q c))/2 +
        2 * ∑ c, ∑ j, V19OperationalBound.guessingLoss I f C n plan decode negate normal c (W := W) j := by
      simp only [V19OperationalBound.componentBound,V19OperationalBound.recordedBound,t,q,cost,
        Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Finset.mul_sum,Finset.sum_div]
    rw [before]
    change _ = _ + _ + 2 * ((∑ c, ∑ j,
      V19OperationalBound.guessingLoss I f C n plan decode negate normal c (W := W) j) / G)
    ring
  have fit : (J I f n : ℝ) ≤ G := Nat.cast_le.mpr (V19PendingSelection.le_padded (J I f n))
  have positiveG : 0 < G := by dsimp [G,publicCount,V19PendingSelection.padded]; positivity
  have time : (J I f n : ℝ)/G * t ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one positiveG).2 fit)
      (show 0 ≤ t by dsimp [t]; positivity)
  have jensen := mean_sqrt q (cost_nonneg I f C n plan decode L negate positive dummy (W := W))
  have root := div_le_div_of_nonneg_right jensen (by norm_num : (0:ℝ) ≤ 2)
  have joined := h.trans_eq expanded |>.trans (add_le_add (add_le_add time root) (le_refl (2*losses)))
  change _ ≤ t + Real.sqrt ((∑ c, cost I f C n plan decode L negate positive dummy (W := W) c) /
      (publicCount I f n : ℝ))/2 + 2*losses at joined
  rw [mean_cost I f C n plan decode L negate positive dummy] at joined
  exact joined

end
end OwfCommit.V19PublicCollision
