import V19RecordedRootMean
import V19SecondPhysicalMiss

/-! Binding with the native second-phase rate, the recorded heavy-source
misses, and the repair costs at reached positions. -/
namespace OwfCommit.V19RecordedBindingBound

open NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey V19NativeCoverage
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev J := (A I f).componentsPred n+1
private abbrev s := (A I f).repetitionsPred n+1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Word := Bits (F.width n)
private abbrev slack := V19SourceExtraction.heavySlack n
private abbrev copy (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19MarkedDecomposition.componentCopies (A I f) n c j

variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

/-- The explicit manuscript second-phase rate at the selected native root. -/
def epsilonFin (i : Copy I f n) : ℝ :=
  let Q := V19SecondRootBudget.root I.wire f n normal i
  SecondPhaseRawCut.manuscriptRate (V19SecondRootBudget.arity (F := F) n) (V19Parameters.k n) 52
    (Q.outputWidth + Q.challenges)

theorem rate_toReal (i : Copy I f n) :
    (V19SecondRootCount.rate I.wire f n normal i).toReal = epsilonFin I f n normal i := by
  unfold V19SecondRootCount.rate epsilonFin
  rw [ENNReal.toReal_ofReal]
  unfold SecondPhaseRawCut.manuscriptRate
  exact le_min (by norm_num) (by positivity)

private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)
  (negate : Bool) (positive : 1 ≤ n)
  (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
  (L : V19InstrumentReflection.Implementation C)

local notation "physical" => (physicalOps I f C n ops)
local notation "initial" => (rawInit I f n init (sites := sites))
local notation "root" => (rawBase I f C n base (sites := sites))
local notation "cands" => V19CandidateCharge.candidates I f C n normal (W := W) (T := T) (sites := sites)
  (padded := padded) (estimates := estimates) (indices := indices) positive (slack n) fingerprint

/-- The conditional second-phase estimate is averaged over the actual
pre-root mask distribution, in which abort contributes zero. -/
theorem thresholdFailure_le (c : Fin (J I f n)) (i : Copy I f n) :
    V19SourceMiss.physicalThresholdFailure I f C n normal ops init base c i L negate positive
      (fun _ => V19MaskCandidates.heavyLeaf I.wire f n normal i (slack n)) (W := W) ≤
        epsilonFin I f n normal i := by
  let μ := V19RootCoverage.preRootLaw I f C n normal physical initial root c i (W := W)
  let e := V19RootCoverage.preRootIndex I f C n normal physical initial root c i (W := W)
  let D := V19GuardedTransfer.recorder I f C n normal physical initial root some (W := W) c
  unfold V19SourceMiss.physicalThresholdFailure V19MarkedMass.mean
  calc
    _ ≤ ∑ a, ProverResponseLaw.prefixWeight μ e a * epsilonFin I f n normal i := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      have seen := (e a).property
      cases read : (e a).val with
      | none =>
        change (0 : ℝ) ≤ epsilonFin I f n normal i
        rw [← rate_toReal]
        exact ENNReal.toReal_nonneg
      | some m =>
        rw [read] at seen
        have clock := V19SourceMiss.preRoot_clock I f C n normal ops init base c i seen
        exact V19SecondPhysicalMiss.thresholdFailure_le I f D n i normal L negate positive W
          (root i m.transcript m.packet m.control (m.memory.sources i))
          m.transcript m.packet m.control m.memory m.state clock
    _ = _ := by rw [← Finset.sum_mul, ProverResponseLaw.prefixWeight_sum, one_mul]

/-- Sum of the physical missed-heavy-index events for the selected copy. -/
def heavyMiss (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  let i := copy I f n c j
  let heavy := V19MaskCandidates.heavyLeaf I.wire f n normal i (slack n)
  let sets := V19MaskCandidates.heavyTable (sites := sites) (indices := indices) I.wire f n normal i (slack n)
  ∑ id : V19SourceMiss.sourceIds I f n i normal,
    V19SourceMiss.physicalHeavyMiss I f C n normal ops init base c i L negate positive
      (fun _ => heavy) (fun m => sets m.transcript) (fun _ => fingerprint) id.val (W := W)

/-- The threshold-failure term is discharged by the actual second-phase run. -/
theorem missCharge_le (c : Fin (J I f n)) (j : Fin (s I f n)) :
    V19CandidateCharge.missCharge I f C n normal ops init base negate positive (slack n) fingerprint L c j (W := W) ≤
      heavyMiss I f C n normal ops init base negate positive fingerprint L c j (W := W) +
        epsilonFin I f n normal (copy I f n c j) := by
  unfold V19CandidateCharge.missCharge heavyMiss
  apply add_le_add le_rfl
  exact thresholdFailure_le I f C n normal ops init base negate positive L c (copy I f n c j) (W := W)

private abbrev LocalRepair :=
  ∀ c j m, some m ∈ (V19RootCoverage.preRootLaw I f C n normal physical initial root
    c (copy I f n c j) (W := W)).support →
    V19RootRepairBound.LocalBounds I f C n normal root c (copy I f n c j) negate m (cands c j m)

variable (repair : LocalRepair I f C n normal ops init base negate positive fingerprint (W := W))

/-- The source guessing loss and local root repair charges, with the same
explicit miss bound used for the root coverage term. -/
def repairBudget (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  V19GuardedTransfer.sourceGuessingLoss I f C n normal physical initial root some negate (W := W) c j +
    (V19RootRepairBound.repairMeanOnSupport I f C n normal physical initial root c (copy I f n c j)
      negate (cands c j) (repair c j) +
    W * (heavyMiss I f C n normal ops init base negate positive fingerprint L c j (W := W) +
      epsilonFin I f n normal (copy I f n c j)))

private theorem lossBound_le (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (c : Fin (J I f n)) (j : Fin (s I f n)) :
    V19PublicRecordingBound.lossBound I f C n normal ops init base negate cands repair c j ≤
      repairBudget I f C n normal ops init base negate positive fingerprint L repair c j := by
  unfold V19PublicRecordingBound.lossBound repairBudget
  refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg W)))
  exact (V19CandidateCharge.outside_le I f C n normal ops init base negate positive (slack n) fingerprint L uses c j).trans
    (missCharge_le I f C n normal ops init base negate positive fingerprint L c j)

private theorem forcedAverage_mono {x y : Fin (J I f n) → Fin (s I f n) → ℝ}
    (le : ∀ c j, x c j ≤ y c j) :
    V19OrderedPublic.forcedAverage I f n x ≤ V19OrderedPublic.forcedAverage I f n y := by
  unfold V19OrderedPublic.forcedAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => le c j

/-- The original oriented opening gap after discharging the second-phase
failure on the physical law. Both appearances of the outside event use the
same missed-heavy-index and second-phase costs. -/
theorem public_bound (dummy : Word (F := F) n)
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W)) :
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (V19RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n (fun c j => 25 / W +
          (heavyMiss I f C n normal ops init base negate positive fingerprint L c j (W := W) +
            epsilonFin I f n normal (copy I f n c j)))/2)/2 +
      2 * V19OrderedPublic.forcedAverage I f n
        (repairBudget I f C n normal ops init base negate positive fingerprint L repair) := by
  apply (V19RecordedRootMean.public_bound I f C n normal ops init base positive (slack n) fingerprint
    negate L dummy uses repair).trans
  have count := forcedAverage_mono I f n (fun c j => add_le_add
    (le_refl (25 / (W : ℝ))) (missCharge_le I f C n normal ops init base negate positive fingerprint L c j (W := W)))
  have losses := forcedAverage_mono I f n (lossBound_le I f C n normal ops init base negate positive fingerprint L
    repair uses)
  gcongr

end
end OwfCommit.V19RecordedBindingBound
