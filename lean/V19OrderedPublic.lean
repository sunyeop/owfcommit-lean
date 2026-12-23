import V19OrderedBound
import V19OrderedSelection
import V19OrderedTarget
import V19OrderedTransfer
import V19OrderedFresh

/-! A single native challenge after the padded choices of component,
repetition and recorded slot, with a bound on the padded public test. -/
namespace OwfCommit.V19OrderedPublic

open ClassicalInteraction NativeSenderOpening RecorderInstrument V19PrivateStopping V19PublicKey
open V19InstrumentReflection
open V19PendingSelection (padded paddedTrial paddedTrial_mass le_padded)
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev J := (A I f).componentsPred n+1
private abbrev s := (A I f).repetitionsPred n+1

abbrev publicCount := padded (J I f n)
abbrev repetitionCount := padded (s I f n)

section Generic

variable {W : ℕ} [NeZero W] (D : Fin (J I f n) → Recording C)
  (slots : (c : Fin (J I f n)) → (D c).Memory → V19ScheduledRecorder.Lists F (A I f) n W)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))

private abbrev copies := V19MarkedDecomposition.componentCopies (A I f) n
private abbrev active := componentActive (A I f) n
private abbrev choose (c : Fin (J I f n)) : Predicate (D c) (A I f) n :=
  fun i t m x => V19ScheduledRecorder.choose I f n i t m (slots c x)

private abbrev copyMemory (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19OrderedCollision.Memory I f (D c) n (copies I f n c j) W

abbrev ComponentMemory (c : Fin (J I f n)) := V19OrderedSelection.Memory (copyMemory I f C n D c (W := W))

abbrev Memory := V19OrderedSelection.Memory (ComponentMemory I f C n D (W := W))

private abbrev copyFirst (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19OrderedCollision.first I f (D c) R n (copies I f n c j) (choose I f C n D slots c) (active I f n c)
    (slots c) dummy

private abbrev copySecond (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19OrderedCollision.second I f (D c) R n (copies I f n c j) (choose I f C n D slots c) (active I f n c)
    (slots c) L negate positive

private abbrev componentFirst (c : Fin (J I f n)) :=
  V19OrderedSelection.first n dummy (copyFirst I f C R n D slots dummy c)

private abbrev componentSecond (c : Fin (J I f n)) :=
  V19OrderedSelection.second n (copySecond I f C R n D slots L negate positive c)

/-- Select a public component and a repetition before handing out the
chosen mask's recorded target. -/
def first : PMF (Bits (F.width n) × Memory I f C n D (W := W)) :=
  V19OrderedSelection.first n dummy (componentFirst I f C R n D slots dummy)

/-- Use the one native key only in the chosen continuation. -/
def second (key : Index.Keys F n) (target : Bits (F.width n)) :
    Memory I f C n D (W := W) → PMF (Option (Bits (F.width n))) :=
  V19OrderedSelection.second n (componentSecond I f C R n D slots L negate positive) key target

def experiment : PMF Bool := V19OrderedSelection.experiment n dummy
  (componentFirst I f C R n D slots dummy) (componentSecond I f C R n D slots L negate positive)

private abbrev componentExperiment (c : Fin (J I f n)) :=
  V19OrderedSelection.experiment n dummy (copyFirst I f C R n D slots dummy c)
    (copySecond I f C R n D slots L negate positive c)

/-- Both padding factors are exact and no terminal law is conditioned. -/
theorem experiment_sum :
    (∑ c : Fin (J I f n), ∑ j : Fin (s I f n),
      (V19OrderedBound.trial I f C R n c (D c) (slots c) L negate positive dummy j true).toReal) =
      (repetitionCount I f n : ℝ) * (publicCount I f n : ℝ) *
        (experiment I f C R n D slots L negate positive dummy true).toReal := by
  have copiesMass (c : Fin (J I f n)) :
      (∑ j, (V19OrderedBound.trial I f C R n c (D c) (slots c) L negate positive dummy j true).toReal) =
        (repetitionCount I f n : ℝ) * (componentExperiment I f C R n D slots L negate positive dummy c true).toReal :=
    V19OrderedSelection.experiment_sum n dummy (copyFirst I f C R n D slots dummy c)
      (copySecond I f C R n D slots L negate positive c)
  simp_rw [copiesMass]
  rw [← Finset.mul_sum, mul_assoc]
  exact congrArg ((repetitionCount I f n : ℝ) * ·) (V19OrderedSelection.experiment_sum n dummy
    (componentFirst I f C R n D slots dummy) (componentSecond I f C R n D slots L negate positive))

variable (normal : (A I f).normal n = true)

private abbrev componentTest (c : Fin (J I f n)) := V19MarkedDecomposition.frozenTest (D c) (A I f) n R
  (choose I f C n D slots c) negate normal c

/-- Select the same padded public component for the frozen opening test. -/
def frozenTest (b : Bool) : PMF Bool := paddedTrial false (fun c => componentTest I f C R n D slots negate normal c b)

abbrev frozenGap : ℝ := (frozenTest I f C R n D slots negate normal false true).toReal -
  (frozenTest I f C R n D slots negate normal true true).toReal

omit [NeZero W] in
theorem frozen_gap : frozenGap I f C R n D slots negate normal =
    (∑ c, V19OrderedBound.stoppedGap I f C R n c (D c) (slots c) negate normal) / (publicCount I f n : ℝ) := by
  have nonzero : (publicCount I f n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  apply (eq_div_iff nonzero).2
  have mass (b : Bool) :
      (∑ c, (componentTest I f C R n D slots negate normal c b true).toReal) =
        (publicCount I f n : ℝ) * (frozenTest I f C R n D slots negate normal b true).toReal :=
    paddedTrial_mass false true (by decide) _
  simp only [V19OrderedBound.stoppedGap,Finset.sum_sub_distrib]
  change _ = (∑ c, (componentTest I f C R n D slots negate normal c false true).toReal) -
    (∑ c, (componentTest I f C R n D slots negate normal c true true).toReal)
  rw [mass,mass]
  unfold frozenGap
  ring

end Generic

private theorem mean_sqrt {N : ℕ} (q : Fin N → ℝ) (nonneg : ∀ i, 0 ≤ q i) :
    (∑ i, Real.sqrt (q i)) / (padded N : ℝ) ≤ Real.sqrt ((∑ i, q i) / (padded N : ℝ)) := by
  let G : ℝ := padded N
  have posG : 0 < G := by dsimp [G,padded]; positivity
  have sumNonneg : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => nonneg i
  have fit : (N : ℝ) ≤ G := Nat.cast_le.mpr (le_padded N)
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

section Bound

variable {W : ℕ} [NeZero W] (D : Fin (J I f n) → Recording C)
  (slots : (c : Fin (J I f n)) → (D c).Memory → V19ScheduledRecorder.Lists F (A I f) n W)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))
  (normal : (A I f).normal n = true)
  (forced : Fin (J I f n) → Fin (s I f n) → ℝ)

abbrev markedFresh (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19OrderedBound.fresh I f C R n c (D c) (slots c) L negate positive (copies I f n c j)

def forcedAverage : ℝ := (∑ c, ∑ j, forced c j) / (publicCount I f n : ℝ)

private def cost (c : Fin (J I f n)) : ℝ :=
  (W : ℝ) * (∑ j, (V19OrderedBound.trial I f C R n c (D c) (slots c) L negate positive dummy j true).toReal) +
    (∑ j, forced c j)/2

private theorem mean_cost :
    (∑ c, cost I f C R n D slots L negate positive dummy forced c) / (publicCount I f n : ℝ) =
      (repetitionCount I f n : ℝ) * W * (experiment I f C R n D slots L negate positive dummy true).toReal +
        forcedAverage I f n forced / 2 := by
  simp only [cost,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    experiment_sum I f C R n D slots L negate positive dummy,forcedAverage]
  have nonzero : (publicCount I f n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  field_simp [nonzero]

/-- The frozen public test is bounded by one collision probability and any
upper bounds on the original-weight fresh-word probabilities. -/
theorem frozen_bound
    (persist : ∀ c j, V19OrderedArrival.DigestSlots (D c) (A I f) n (copies I f n c j) (slots c))
    (fresh_le : ∀ c j, markedFresh I f C R n D slots L negate positive c j ≤ forced c j) :
    |frozenGap I f C R n D slots negate normal| ≤
      (1/2 : ℝ)^(s I f n)/2 +
        Real.sqrt ((repetitionCount I f n : ℝ) * W *
          (experiment I f C R n D slots L negate positive dummy true).toReal + forcedAverage I f n forced / 2) / 2 := by
  let G : ℝ := publicCount I f n
  let t : ℝ := (1/2 : ℝ)^(s I f n)/2
  let q := cost I f C R n D slots L negate positive dummy forced
  let g := fun c => V19OrderedBound.stoppedGap I f C R n c (D c) (slots c) negate normal
  have positiveG : 0 < G := by dsimp [G,publicCount,padded]; positivity
  have fit : (J I f n : ℝ) ≤ G := Nat.cast_le.mpr (le_padded _)
  have q_nonneg (c : Fin (J I f n)) : 0 ≤ q c := by
    unfold q cost
    apply add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
    apply div_nonneg (Finset.sum_nonneg fun j _ => le_trans ?_ (fresh_le c j)) (by norm_num)
    exact ENNReal.toReal_nonneg
  have point (c : Fin (J I f n)) : |g c| ≤ t + Real.sqrt (q c) / 2 := by
    refine (V19OrderedBound.stopped_bound I f C R n c (D c) (slots c) L negate positive dummy normal (persist c)).trans ?_
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => fresh_le c j) (by norm_num)
  have tail : (J I f n : ℝ) / G * t ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one positiveG).2 fit)
      (show 0 ≤ t by dsimp [t]; positivity)
  rw [frozen_gap I f C R n D slots negate normal,abs_div,abs_of_pos positiveG]
  calc
    _ ≤ (∑ c, |g c|) / G := div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) positiveG.le
    _ ≤ (∑ c, (t + Real.sqrt (q c) / 2)) / G :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => point c) positiveG.le
    _ = (J I f n : ℝ)/G * t + ((∑ c, Real.sqrt (q c))/G)/2 := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.sum_div]
      ring
    _ ≤ t + Real.sqrt ((∑ c, q c)/G)/2 :=
      add_le_add tail (div_le_div_of_nonneg_right (mean_sqrt q q_nonneg) (by norm_num))
    _ = _ := by rw [show (∑ c, q c)/G = _ from mean_cost I f C R n D slots L negate positive dummy forced]

end Bound

section Native

private abbrev publicRule := V19Abort.rule I.wire f

variable (normal : (A I f).normal n = true)
variable {W : ℕ} [NeZero W] {U Y Ω E Z : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype Z]
  (sourceInitial : Fin ((A I f).copies.count n) → U)
  (source : Fin ((A I f).copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (sourceSave : Fin ((A I f).copies.count n) → Y → U)
  (root : Fin ((A I f).copies.count n) → Transcript → Message → C.Control → U → Plan Ω E Z C.memory)
  (decode : Z → Option (Bits (F.width n)))
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))

private abbrev nativeRecorder (c : Fin (J I f n)) :=
  V19OrderedTransfer.rec I.wire f n normal c sourceInitial source sourceSave root decode (W := W)

private abbrev nativeSlots (c : Fin (J I f n))
    (m : (nativeRecorder I f C n normal sourceInitial source sourceSave root decode (W := W) c).Memory) := m.lists

private abbrev nativeTest := V19OriginalGap.ordinaryTest (C := C) (A I f) n (publicRule I f) negate normal

/-- The ordinary test of the original sender with the padded public component. -/
def ordinaryTest (b : Bool) : PMF Bool := paddedTrial false (fun c => nativeTest I f C n normal negate c b)

abbrev ordinaryGap : ℝ := (ordinaryTest I f C n normal negate false true).toReal -
  (ordinaryTest I f C n normal negate true true).toReal

/-- Multiplying by the public padding factor recovers the whole original
sender's oriented opening gap. -/
theorem whole_gap : (publicCount I f n : ℝ) * ordinaryGap I f C n normal negate =
    orient negate ((test C ((publicRule I f).protocol (A I f).copies.protocol) n ((publicRule I f).valid n)).signedGap
      ((publicRule I f).protocol (A I f).copies.protocol) n) := by
  have mass (b : Bool) : (∑ c, (nativeTest I f C n normal negate c b true).toReal) =
      (publicCount I f n : ℝ) * (ordinaryTest I f C n normal negate b true).toReal :=
    paddedTrial_mass false true (by decide) _
  rw [ordinaryGap,mul_sub,← mass,← mass,← Finset.sum_sub_distrib]
  exact V19OriginalGap.ordinary_sum (C := C) (A I f) n (publicRule I f) negate normal

private abbrev terminal (c : Fin (J I f n)) :=
  V19OriginalGap.terminal (C := C) (A I f) n (publicRule I f) negate normal c

abbrev nativeExperiment := experiment I f C (publicRule I f) n
  (nativeRecorder I f C n normal sourceInitial source sourceSave root decode (W := W))
  (nativeSlots I f C n normal sourceInitial source sourceSave root decode (W := W)) L negate positive dummy

abbrev nativeMarkedFresh := markedFresh I f C (publicRule I f) n
  (nativeRecorder I f C n normal sourceInitial source sourceSave root decode (W := W))
  (nativeSlots I f C n normal sourceInitial source sourceSave root decode (W := W)) L negate positive

private abbrev signedSource (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19OrderedTransfer.sourceGuessingLoss I.wire f n normal c sourceInitial source sourceSave root decode
    (V19OrderedTarget.choose n I f (W := W)) (terminal I f C n normal negate c) j

private abbrev signedRoot (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19OrderedTransfer.rootGuessingLoss I.wire f n normal c sourceInitial source sourceSave root decode
    (V19OrderedTarget.choose n I f (W := W)) (terminal I f C n normal negate c) j

/-- Average the signed changes at the actual source and post-mask captures
over the padded public-component selection. -/
def guessingAverage : ℝ :=
  (∑ c, ((∑ j, signedSource I f C n normal sourceInitial source sourceSave root decode negate (W := W) c j) +
    ∑ j, signedRoot I f C n normal sourceInitial source sourceSave root decode negate (W := W) c j)) /
    (publicCount I f n : ℝ)

private theorem native_persist (c : Fin (J I f n)) (j : Fin (s I f n)) :
    V19OrderedArrival.DigestSlots (nativeRecorder I f C n normal sourceInitial source sourceSave root decode (W := W) c)
      (A I f) n (copies I f n c j) (nativeSlots I f C n normal sourceInitial source sourceSave root decode c) :=
  V19OrderedTarget.digestSlots (F := F) (A I f) n (W := W) (V19OrderedRecorder.SourceClock.native I.wire f n normal)
    (active I f n c) sourceInitial source sourceSave root decode (copies I f n c j)

/-- The padded ordinary gap differs from the padded frozen gap by exactly
the original-weight signed source and root losses. -/
theorem ordinary_gap : ordinaryGap I f C n normal negate =
    frozenGap I f C (publicRule I f) n
      (nativeRecorder I f C n normal sourceInitial source sourceSave root decode (W := W))
      (nativeSlots I f C n normal sourceInitial source sourceSave root decode) negate normal +
    2 * guessingAverage I f C n normal sourceInitial source sourceSave root decode negate (W := W) := by
  let u := nativeTest I f C n normal negate
  let D := nativeRecorder I f C n normal sourceInitial source sourceSave root decode (W := W)
  let slots := nativeSlots I f C n normal sourceInitial source sourceSave root decode (W := W)
  let g := fun c => V19OrderedBound.stoppedGap I f C (publicRule I f) n c (D c) (slots c) negate normal
  let sourceLoss := signedSource I f C n normal sourceInitial source sourceSave root decode negate (W := W)
  let rootLoss := signedRoot I f C n normal sourceInitial source sourceSave root decode negate (W := W)
  let G : ℝ := publicCount I f n
  have nonzero : G ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have mass (b : Bool) : (∑ c, (u c b true).toReal) = G * (ordinaryTest I f C n normal negate b true).toReal :=
    paddedTrial_mass false true (by decide) _
  have ordinary : ordinaryGap I f C n normal negate =
      (∑ c, ((u c false true).toReal - (u c true true).toReal)) / G := by
    apply (eq_div_iff nonzero).2
    rw [Finset.sum_sub_distrib,mass,mass]
    unfold ordinaryGap
    ring
  have point (c : Fin (J I f n)) :
      (u c false true).toReal - (u c true true).toReal =
      g c + 2 * ((∑ j, sourceLoss c j) + ∑ j, rootLoss c j) :=
    V19OrderedTransfer.ordinary_frozen I.wire f n normal c sourceInitial source sourceSave root decode
      (V19OrderedTarget.choose n I f (W := W)) negate
  rw [ordinary,frozen_gap I f C (publicRule I f) n D slots negate normal]
  simp_rw [point]
  change (∑ c, (g c + 2 * ((∑ j, sourceLoss c j) + ∑ j, rootLoss c j))) / G =
    (∑ c, g c)/G + 2 * ((∑ c, ((∑ j, sourceLoss c j) + ∑ j, rootLoss c j)) / G)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- The public ordinary test has the same single native collision term,
plus the signed changes from both ordered physical captures. -/
theorem ordinary_bound (forced : Fin (J I f n) → Fin (s I f n) → ℝ)
    (fresh_le : ∀ c j, nativeMarkedFresh I f C n normal sourceInitial source sourceSave root decode
      L negate positive (W := W) c j ≤ forced c j) :
    ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((repetitionCount I f n : ℝ) * W *
        (nativeExperiment I f C n normal sourceInitial source sourceSave root decode L negate positive dummy
          (W := W) true).toReal + forcedAverage I f n forced / 2) / 2 +
      2 * guessingAverage I f C n normal sourceInitial source sourceSave root decode negate (W := W) := by
  rw [ordinary_gap I f C n normal sourceInitial source sourceSave root decode negate (W := W)]
  apply add_le_add _ le_rfl
  exact (le_abs_self _).trans (frozen_bound I f C (publicRule I f) n
    (nativeRecorder I f C n normal sourceInitial source sourceSave root decode)
    (nativeSlots I f C n normal sourceInitial source sourceSave root decode) L negate positive dummy normal forced
    (native_persist I f C n normal sourceInitial source sourceSave root decode) fresh_le)

/-- The forced branch-two experiment measures the fresh word from the
actual post-mask continuation even when there is no selected first mark. -/
def forcedSuccess (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  (V19ForcedCertificate.success (V19OrderedFresh.orderedExperiment I f C (publicRule I f) n
    (W := W) (V19OrderedRecorder.SourceClock.native I.wire f n normal) (active I f n c)
    sourceInitial source sourceSave root decode (copies I f n c j) L negate positive)).toReal

private theorem forced_success_le (c : Fin (J I f n)) (j : Fin (s I f n)) :
    nativeMarkedFresh I f C n normal sourceInitial source sourceSave root decode L negate positive (W := W) c j ≤
      forcedSuccess I f C n normal sourceInitial source sourceSave root decode L negate positive (W := W) c j := by
  have enabled : active I f n c (copies I f n c j) = true := V19PendingSelection.copy_active I f n c j
  have h := V19OrderedFresh.ordered_forced_success_le I f C (publicRule I f) n (W := W)
    (V19OrderedRecorder.SourceClock.native I.wire f n normal) (active I f n c)
    sourceInitial source sourceSave root decode (copies I f n c j) L negate positive normal enabled
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

/-- Bound the actual public test with one native challenge, unfiltered
forced fresh-word trials and signed source and post-mask guessing losses. -/
theorem physical_bound :
    ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((repetitionCount I f n : ℝ) * W *
        (nativeExperiment I f C n normal sourceInitial source sourceSave root decode L negate positive dummy
          (W := W) true).toReal +
        forcedAverage I f n (forcedSuccess I f C n normal sourceInitial source sourceSave root decode L negate positive
          (W := W)) / 2) / 2 +
      2 * guessingAverage I f C n normal sourceInitial source sourceSave root decode negate (W := W) :=
  ordinary_bound I f C n normal sourceInitial source sourceSave root decode L negate positive dummy
    (forcedSuccess I f C n normal sourceInitial source sourceSave root decode L negate positive)
    (forced_success_le I f C n normal sourceInitial source sourceSave root decode L negate positive)

end Native

end
end OwfCommit.V19OrderedPublic
