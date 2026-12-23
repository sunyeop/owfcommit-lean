import V19MaskCount
import V19CandidateCharge
import V19RootCandidateMean

/-! Apply the native root estimate to the protected source log and carry
the resulting candidate cost into the original opening bound. -/
namespace OwfCommit.V19RecordedRootMean

open NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey V19NativeCoverage
open V19PrivateStopping V19CausalIH
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19ParentCountingLaw.guarded OwfCommit.V19ParentCountingLaw.choose from V19ParentCountingLaw
open private OwfCommit.V19MaskCount.savedAt from V19MaskCount
open private OwfCommit.V19SubtreeTupleLaw.expect_mono_support from V19SubtreeTupleLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Word := Bits (F.width n)

variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)

local notation "physical" => (physicalOps I f C n ops)
local notation "initial" => (rawInit I f n init (sites := sites))
local notation "root" => (rawBase I f C n base (sites := sites))

variable (positive : 1 ≤ n) (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)

open V19FreshParent (LeafPast sourceRows tape blankParents sourceCut)
open V19ParentJobCoins (jobs)
open V19ParentCountingLaw (freshJobs)
open NativeTape.Reader (firstParents)

private abbrev recording (c : Fin (J I f n)) : Recording C :=
  OwfCommit.V19ParentCountingLaw.guarded I f C n normal physical initial root c (W := W)

local notation "D₀" => (recording I f C n normal ops init base (W := W))
local notation "R₀" => (V19Abort.rule I.wire f)
local notation "choose₀" => (OwfCommit.V19ParentCountingLaw.choose I f C n normal physical initial root (W := W))

/-- The actual mask-candidate mean is bounded uniformly, with prior
source, parent and mask aborts retaining their zero scores. -/
theorem candidateMean_le (c : Fin (J I f n)) (i : Copy I f n) :
    candidateMean I f C n normal physical initial root c i (W := W)
      (V19MaskCandidates.atMask I.wire f n normal i positive slack fingerprint) ≤ 25 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 25)).mp
  rw [show ENNReal.ofReal 25 = (25 : ℝ≥0∞) by norm_num]
  refine (V19MaskCount.candidateMean_le f n I C normal physical initial root c i slack fingerprint positive).trans ?_
  let saved : Transcript → (D₀ c).Memory → ℕ → Finset Message :=
    OwfCommit.V19MaskCount.savedAt f n I normal i slack fingerprint (W := W) (sites := sites)
  have stable (t : Transcript) (m : (D₀ c).Memory) (tail : Transcript)
      (reached : V19SourceClock.boundary I.wire f n normal i ≤ t.length) :
      saved (t ++ tail) m = saved t m :=
    V19MaskCandidates.saved_append (sites := sites) I.wire f n normal i slack fingerprint
      (V19RawSource.erase (m.sources i)) t tail reached
  have small (t : Transcript) (m : (D₀ c).Memory) (id : ℕ) : (saved t m id).card ≤ 2 :=
    (V19MaskCandidates.saved_card (sites := sites) I.wire f n normal i slack fingerprint
      (V19RawSource.erase (m.sources i)) t id).trans (by decide)
  have sameScore :
      (fun p : Option (Row (D₀ c)) =>
        (V19MaskCount.pendingCount f n I C normal physical initial root c i slack fingerprint p : ℝ≥0∞)) =
      (fun p => p.elim 0 fun row => ((V19ParentStep.wordsAt I.wire f (D₀ c) n normal i saved
        (V19SourceClock.shape I.wire f n normal i) [] row).card : ℝ≥0∞)) := by
    funext p
    cases p with
    | none => simp only [V19MaskCount.pendingCount,Option.elim_none,Nat.cast_zero]
    | some row => rfl
  rw [sameScore]
  simp only [V19MaskCount.pendingJobLaw, expect_bind]
  apply expect_le_const
  intro leaf
  let r := tape I.wire f n normal i leaf (blankParents I.wire f n normal i)
  let active := componentActive (A I f) n c
  let μ := sourceRows I.wire f (D₀ c) R₀ n normal i (choose₀ c) active r
  refine (OwfCommit.V19SubtreeTupleLaw.expect_mono_support μ (g := fun _ => (25 : ℝ≥0∞)) ?_).trans_eq
    (expect_const μ 25)
  intro p live
  have atClock (x : Row (D₀ c)) (eq : p = some x) :
      x.transcript.length = V19SourceClock.boundary I.wire f n normal i := by
    rw [eq] at live
    exact V19FreshParent.sourceRows_clock I.wire f (D₀ c) R₀ n normal i (choose₀ c) active r live
  exact (V19RootCandidateMean.mean_lt I.wire f n normal i (D₀ c) saved stable small p atClock).le

private abbrev copy (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19MarkedDecomposition.componentCopies (A I f) n c j

local notation "cands" => V19CandidateCharge.candidates I f C n normal (W := W) (T := T) (sites := sites)
  (padded := padded) (estimates := estimates) (indices := indices) positive slack fingerprint

variable (negate : Bool) (L : V19InstrumentReflection.Implementation C)

/-- The leading candidate cost is explicit on every component and repetition. -/
theorem planCharge_le (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (c : Fin (J I f n)) (j : Fin (s I f n)) :
    planCharge I f C n normal ops init base cands c j ≤ 25 / W +
      V19CandidateCharge.missCharge I f C n normal ops init base negate positive slack fingerprint L c j (W := W) := by
  refine (V19CandidateCharge.planCharge_le I f C n normal ops init base negate positive slack fingerprint L uses c j).trans ?_
  exact add_le_add (div_le_div_of_nonneg_right
    (candidateMean_le I f C n normal ops init base positive slack fingerprint c (copy I f n c j))
    (Nat.cast_nonneg W)) le_rfl

/-- Binding on the original measured sender, with the explicit candidate
cost and the remaining physical miss events. -/
theorem public_bound (dummy : Word (F := F) n)
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (repair : ∀ c j m, some m ∈ (V19RootCoverage.preRootLaw I f C n normal physical initial root
      c (copy I f n c j) (W := W)).support →
      V19RootRepairBound.LocalBounds I f C n normal root c (copy I f n c j)
        negate m (cands c j m)) :
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (V19RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n (fun c j => 25 / W +
          V19CandidateCharge.missCharge I f C n normal ops init base negate positive slack fingerprint L c j (W := W))/2)/2 +
      2 * V19OrderedPublic.forcedAverage I f n
        (V19PublicRecordingBound.lossBound I f C n normal ops init base negate cands repair) := by
  apply (V19CandidateCharge.public_bound I f C n normal ops init base negate positive slack fingerprint L dummy uses repair).trans
  have avg : V19OrderedPublic.forcedAverage I f n
      (V19CandidateCharge.charge I f C n normal ops init base negate positive slack fingerprint L (W := W)) ≤
      V19OrderedPublic.forcedAverage I f n (fun c j => 25 / W +
        V19CandidateCharge.missCharge I f C n normal ops init base negate positive slack fingerprint L c j (W := W)) := by
    unfold V19OrderedPublic.forcedAverage
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro c _
    apply Finset.sum_le_sum
    intro j _
    unfold V19CandidateCharge.charge
    exact add_le_add (div_le_div_of_nonneg_right
      (candidateMean_le I f C n normal ops init base positive slack fingerprint c (copy I f n c j))
      (Nat.cast_nonneg W)) le_rfl
  gcongr

end
end OwfCommit.V19RecordedRootMean
