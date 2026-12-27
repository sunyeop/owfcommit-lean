import OwfCommit.Recording.HeavySources.CapturedCut
import OwfCommit.Recording.HeavySources.MissPairs

/-! Average the genuine source-miss score and two-stop replay over the
guarded pre-source law, with aborts at their original weights. -/
namespace OwfCommit.HeavySourceCost

open NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey
open PrivateStopping CausalIH SourceStopExecution.Recorder
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.SubtreeTupleLaw.expect_finsetSum
  OwfCommit.SubtreeTupleLaw.expect_mul_left from OwfCommit.Trees.SubtreeTupleLaw

private theorem ennreal_count_le {sites T : ℕ} (miss : Fin sites → ℝ≥0∞) (pair : ℝ≥0∞)
    {cost : ℝ} (cost_nonneg : 0 ≤ cost)
    (miss_finite : ∀ site, miss site ≠ ⊤) (pair_finite : pair ≠ ⊤)
    (bound : (∑ site, (miss site).toReal) ≤ cost + (T : ℝ) * pair.toReal) :
    (∑ site, miss site) ≤ ENNReal.ofReal cost + (T : ℝ≥0∞) * pair := by
  have lifted := ENNReal.ofReal_le_ofReal bound
  rw [← ENNReal.toReal_sum (fun site _ => miss_finite site),
    ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun site _ => miss_finite site),
    ENNReal.ofReal_add cost_nonneg (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg T),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal pair_finite] at lifted
  exact lifted

private theorem fresh_capture_count_le {sites padded dim estimates seeds indices fingerprints T : ℕ}
    {Image : Type} [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (R : Operations sites padded dim estimates seeds indices fingerprints Image)
    (heavy : Fin sites → Fin indices → Finset Image) (s : Memory dim) (pad : sites ≤ padded) :
    (∑ site, ((HeavyMissPairs.freshCapture (T := T) R s).map
      (fun u => decide (HeavyMissPairs.freshMiss R heavy site u))) true) ≤
      ENNReal.ofReal ((padded : ℝ) * sites / T) + (T : ℝ≥0∞) *
        (((NativeSourcePair.sampledFull {R with heavy := heavy} s T).map
          (NativeSourcePair.score {R with heavy := heavy})) true) := by
  have bound := HeavyMissPairs.freshMiss_le_sampledPair R heavy s (T := T) pad
  rw [← HeavyMissPairs.sampledFull_with_heavy R heavy (T := T) s] at bound
  simp only [SourceMiss.mass] at bound
  exact ennreal_count_le _ _ (by positivity) (fun _ => PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _) bound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev J := (A I f).componentsPred n+1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Word := Bits (F.width n)

variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := RawSource.Raw T padded estimates seeds indices fingerprints

variable (ops : Copy I f n → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)

private abbrev D (c : Fin (J I f n)) : Recording C :=
  OwfCommit.HeavyCapturedCut.recording I f C n normal ops init base c (W := W)

local notation "D₀" => (D I f C n normal ops init base (W := W))
local notation "before₀" => (HeavyCapturedCut.before I f C n normal ops init base (W := W))
local notation "table₀" => (MaskCandidates.heavyTable (sites := sites) (indices := indices)
  I.wire f n normal · (TreeSourceExtraction.heavySlack n) ·)

variable (c : Fin (J I f n)) (i : Copy I f n)

/-- The actual two-stop replay at the retained sender state. The protected
heavy table is only read in scoring the unchanged physical outcomes. -/
def localPair : Option (Row (D₀ c)) → PMF Bool
  | none => PMF.pure false
  | some p =>
    let R := ops i p.transcript p.control
    let atPrefix := {R with heavy := table₀ i p.transcript}
    (NativeSourcePair.sampledFull atPrefix ⟨true,p.state⟩ T).map (NativeSourcePair.score atPrefix)

local notation "localPair₀" => (localPair I f C n normal ops init base (W := W) c i)

theorem localPair_eq (p : Row (D₀ c)) :
    localPair₀ (some p) =
      ({ops i p.transcript p.control with heavy := table₀ i p.transcript}).sampledPair ⟨true,p.state⟩ T := by
  exact NativeSourcePair.sampledPair_eq_actual _ _ _

/-- A prefix abort is a failed pair trial. Live outcomes retain the exact
unconditional pair probability from the native recorder. -/
def pairLaw : PMF Bool := (before₀ c i).bind localPair₀

def avgPair : ℝ := (pairLaw I f C n normal ops init base (W := W) c i true).toReal

theorem pairLaw_true :
    pairLaw I f C n normal ops init base (W := W) c i true =
      expect (before₀ c i) (fun p => localPair₀ p true) := PMF.bind_apply ..

/-- The actual fresh capture and terminal basis read at this prefix, using
its own raw log and protected source table to score a missed site. -/
def freshMissAt (site : Fin sites) : Option (Row (D₀ c)) → ℝ≥0∞
  | none => 0
  | some p =>
    let R := ops i p.transcript p.control
    ((HeavyMissPairs.freshCapture (T := T) R ⟨true,p.state⟩).map
      (fun u => decide (HeavyMissPairs.freshMiss R (table₀ i p.transcript) site u))) true

local notation "freshMissAt₀" => (freshMissAt I f C n normal ops init base (W := W) c i)

def weightedMiss : ℝ≥0∞ :=
  ∑ site, expect (before₀ c i) (freshMissAt₀ site)

theorem weightedMiss_eq_expect :
    weightedMiss I f C n normal ops init base (W := W) c i =
      expect (before₀ c i) (fun p => ∑ site, freshMissAt₀ site p) :=
  (OwfCommit.SubtreeTupleLaw.expect_finsetSum ..).symm

private abbrev sampling := (padded : ℝ) * sites / T

private theorem local_bound (pad : sites ≤ padded) (p : Option (Row (D₀ c))) :
    (∑ site, freshMissAt₀ site p) ≤
      (if p.isSome then ENNReal.ofReal (sampling (padded := padded) (sites := sites) (T := T)) else 0) +
        (T : ℝ≥0∞) * localPair₀ p true := by
  cases p with
  | none => simp [freshMissAt,localPair,PMF.pure_apply]
  | some p =>
    simpa only [freshMissAt, localPair, Option.isSome_some, ite_true] using
      fresh_capture_count_le (ops i p.transcript p.control) (table₀ i p.transcript)
        ⟨true,p.state⟩ (T := T) pad

/-- The sampling term is paid only on the original live prefix mass. -/
theorem weightedMiss_le_live (pad : sites ≤ padded) :
    weightedMiss I f C n normal ops init base (W := W) c i ≤
      ENNReal.ofReal (sampling (padded := padded) (sites := sites) (T := T)) *
        ((before₀ c i).map Option.isSome) true +
      (T : ℝ≥0∞) * pairLaw I f C n normal ops init base (W := W) c i true := by
  let μ := before₀ c i
  let a := ENNReal.ofReal (sampling (padded := padded) (sites := sites) (T := T))
  rw [weightedMiss_eq_expect]
  refine (expect_mono μ (local_bound I f C n normal ops init base c i pad)).trans_eq ?_
  have part (p : Option (Row (D₀ c))) : (if p.isSome then a else 0) =
      a * (if p.isSome then 1 else 0) := by cases p <;> simp
  change expect μ (fun p => (if p.isSome then a else 0) + (T : ℝ≥0∞) * localPair₀ p true) = _
  simp_rw [part]
  have add (g h : Option (Row (D₀ c)) → ℝ≥0∞) :
      expect μ (fun q => g q + h q) = expect μ g + expect μ h := by
    simp only [expect,mul_add,ENNReal.tsum_add]
  rw [add,OwfCommit.SubtreeTupleLaw.expect_mul_left,
    OwfCommit.SubtreeTupleLaw.expect_mul_left,expect_indicator,pairLaw_true]

/-- No conditioning on prefix survival is needed for the manuscript cost. -/
theorem weightedMiss_le (pad : sites ≤ padded) :
    (weightedMiss I f C n normal ops init base (W := W) c i).toReal ≤
      (padded : ℝ) * sites / T + (T : ℝ) * avgPair I f C n normal ops init base (W := W) c i := by
  let a := ENNReal.ofReal (sampling (padded := padded) (sites := sites) (T := T))
  let q := pairLaw I f C n normal ops init base (W := W) c i true
  have live : ((before₀ c i).map Option.isSome) true ≤ 1 := PMF.coe_le_one _ _
  have weakened : weightedMiss I f C n normal ops init base (W := W) c i ≤ a + (T : ℝ≥0∞) * q :=
    (weightedMiss_le_live I f C n normal ops init base c i pad).trans
      (add_le_add_left ((mul_le_mul_of_nonneg_left live zero_le).trans_eq (mul_one a)) _)
  have q_finite : q ≠ ⊤ := (pairLaw I f C n normal ops init base (W := W) c i).apply_ne_top _
  have finite := ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) q_finite
  have bound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,finite⟩) weakened
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top finite,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0 ≤ (↑padded : ℝ) * sites / T)] at bound
  exact bound

/-- At the native number of sources, the additive term uses the actual
tree's number of leaves. -/
theorem native_weightedMiss_le (slots : sites = ProtectedMiss.sitesAt I f n) (pad : sites ≤ padded) :
    (weightedMiss I f C n normal ops init base (W := W) c i).toReal ≤
      (padded : ℝ) * ProtectedMiss.sitesAt I f n / T +
        (T : ℝ) * avgPair I f C n normal ops init base (W := W) c i := by
  simpa only [← slots] using weightedMiss_le I f C n normal ops init base c i pad

end
end OwfCommit.HeavySourceCost
