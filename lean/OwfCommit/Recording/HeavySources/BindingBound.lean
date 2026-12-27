import OwfCommit.Recording.HeavySources.Readout

/-! The native public binding bound with the physical two-stop source cost
used in both the coverage and repair terms. -/
namespace OwfCommit.HeavyBindingBound

open NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey NativeCoverage
open PrivateStopping SourceStopExecution.Recorder
open scoped Classical
noncomputable section

open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.RecordedBindingBound.LocalRepair OwfCommit.RecordedBindingBound.forcedAverage_mono
  from OwfCommit.Binding.Reduction.RecordedBindingBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true) (b : ℕ)
  {W T padded estimates : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev copy (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  MarkedDecomposition.componentCopies (A I f) n c j
private abbrev slots := ProtectedMiss.sitesAt I f n
private abbrev seeds := 2^TreeSourceExtraction.fingerprintBits (d n) b
private abbrev indices := ProtectedMiss.indicesAt n
private abbrev Raw := RawSource.Raw T padded estimates (seeds (d := d) n b) (indices n) (2^b)
private abbrev fp := LoggedFingerprint.fingerprint (d n) b

variable (ops : Copy I f n → Transcript → C.Control →
    Operations (slots I f n) padded C.memory estimates (seeds (d := d) n b) (indices n) (2^b) (Bits (d n)))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates) →
    Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)

local notation "physical" => (physicalOps I f C n ops)
local notation "initial" => (rawInit I f n init (sites := slots I f n))
local notation "root" => (rawBase I f C n base (sites := slots I f n))
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f C n normal ops init base (W := W))
local notation "before₀" => (HeavyCapturedCut.before I f C n normal ops init base (W := W))
local notation "cands₀" => (CandidateCharge.candidates I f C n normal positive
  (TreeSourceExtraction.heavySlack n) (fp (d := d) n b) (sites := slots I f n) (W := W) (T := T)
  (padded := padded) (estimates := estimates) (indices := indices n))

/-- The finite second-phase rate and the physical two-stop cost of the
protected source readout for this selected copy. -/
def outsideBudget (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  let i := copy I f n c j
  ((padded : ℝ) * slots I f n / T +
      (T : ℝ) * HeavySourceCost.avgPair I f C n normal ops init base (W := W) c i) +
    RecordedBindingBound.epsilonFin I f n normal i

variable (repair : OwfCommit.RecordedBindingBound.LocalRepair I f C n normal ops init base negate positive
  (fp (d := d) n b) (W := W))

/-- The source guessing loss and the support-averaged root repair cost,
including the same outside budget as in the coverage calculation. -/
def repairBudget (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  GuardedTransfer.sourceGuessingLoss I f C n normal physical initial root some negate (W := W) c j +
    (RootRepairBound.repairMeanOnSupport I f C n normal physical initial root c (copy I f n c j)
      negate (cands₀ c j) (repair c j) + W * outsideBudget I f C n normal b ops init base (W := W) c j)

/-- The oriented native opening gap is bounded by the physical root
collision experiment, two-stop source cost, and source and root repair charges. -/
theorem public_bound (dummy : Bits (F.width n))
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (pad : slots I f n ≤ padded)
    (readout : ∀ c j, HeavyReadout.Readout I f C n normal b ops init base positive L negate c
      (copy I f n c j) (W := W))
    (matched : ∀ c j (p : Row (D₀ c)), some p ∈ (before₀ c (copy I f n c j)).support →
      (ops (copy I f n c j) p.transcript p.control).fingerprint = fp (d := d) n b) :
    OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((OrderedPublic.repetitionCount I f n : ℝ) * W *
        (RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        OrderedPublic.forcedAverage I f n
          (fun c j => 25 / W + outsideBudget I f C n normal b ops init base (W := W) c j)/2)/2 +
      2 * OrderedPublic.forcedAverage I f n (repairBudget I f C n normal b ops init base positive negate repair) := by
  apply (RecordedBindingBound.public_bound I f C n normal ops init base negate positive (fp (d := d) n b)
    L repair dummy uses).trans
  have outside (c : Fin (J I f n)) (j : Fin (s I f n)) :
      RecordedBindingBound.heavyMiss I f C n normal ops init base negate positive (fp (d := d) n b) L c j (W := W) +
          RecordedBindingBound.epsilonFin I f n normal (copy I f n c j) ≤
        outsideBudget I f C n normal b ops init base (W := W) c j := by
    exact add_le_add (HeavyReadout.heavyMiss_le I f C n normal b ops init base positive L negate
      c j pad (readout c j) (matched c j) (W := W)) le_rfl
  have coverage := OwfCommit.RecordedBindingBound.forcedAverage_mono I f n
    (fun c j => add_le_add (le_refl (25 / (W : ℝ))) (outside c j))
  have losses := OwfCommit.RecordedBindingBound.forcedAverage_mono I f n
    (fun c j => show RecordedBindingBound.repairBudget I f C n normal ops init base negate positive
        (fp (d := d) n b) L repair c j ≤ repairBudget I f C n normal b ops init base positive negate repair c j by
      unfold RecordedBindingBound.repairBudget repairBudget
      exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (outside c j) (Nat.cast_nonneg _))))
  gcongr

end
end OwfCommit.HeavyBindingBound
