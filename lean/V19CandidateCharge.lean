import V19PublicRecordingBound
import V19ProtectedMiss

/-! The charge in the public binding inequality with candidates read from
the actual source log and the selected mask. -/
namespace OwfCommit.V19CandidateCharge
open NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey V19NativeCoverage
open scoped Classical ENNReal
noncomputable section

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
private abbrev Source := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
private abbrev Mask := V19PostMaskCut.Masked C (V19OrderedRecorder.Memory F (A I f) n W
  (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints)))

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)
  (negate : Bool)

variable (positive : 1 ≤ n) (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
private abbrev copy (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  V19MarkedDecomposition.componentCopies (A I f) n c j

def candidates (c : Fin (J I f n)) (j : Fin (s I f n)) :
    Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded) (estimates := estimates)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints) → Finset (Word (F := F) n) :=
  V19MaskCandidates.atMask I.wire f n normal (copy I f n c j) positive slack fingerprint

local notation "cands" => candidates I f C n normal (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (indices := indices) positive slack fingerprint

variable (L : V19InstrumentReflection.Implementation C)

def missCharge (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  let i := copy I f n c j
  let h := V19MaskCandidates.heavyLeaf I.wire f n normal i slack
  let sets := V19MaskCandidates.heavyTable (sites := sites) (indices := indices) I.wire f n normal i slack
  (∑ id : V19SourceMiss.sourceIds I f n i normal,
    V19SourceMiss.physicalHeavyMiss I f C n normal ops init base c i L negate positive
      (fun _ => h) (fun m => sets m.transcript) (fun _ => fingerprint) id.val (W := W)) +
    V19SourceMiss.physicalThresholdFailure I f C n normal ops init base c i L negate positive
      (fun _ => h) (W := W)

theorem outside_le (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (c : Fin (J I f n)) (j : Fin (s I f n)) :
    outsideMean I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
      (rawBase I f C n base) c (copy I f n c j) (cands c j) ≤
      missCharge I f C n normal ops init base negate positive slack fingerprint L c j (W := W) := by
  let i := copy I f n c j
  let sets := V19MaskCandidates.heavyTable (sites := sites) (indices := indices) I.wire f n normal i slack
  have eq := V19SourceMiss.physicalOutside_eq_outsideMean I f C n normal ops init base c i L negate positive
    (fun m => sets m.transcript) (fun _ => fingerprint) uses j rfl
  exact eq.ge.trans (V19SourceMiss.physical_outside_le I f C n normal ops init base c i L negate positive
    (fun _ => V19MaskCandidates.heavyLeaf I.wire f n normal i slack)
    (fun m => sets m.transcript) (fun _ => fingerprint))

/-- Only the mean of the actual candidate count, missed heavy source indices
and failure of the checked threshold formula enter this copy's charge. -/
theorem planCharge_le (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (c : Fin (J I f n)) (j : Fin (s I f n)) :
    planCharge I f C n normal ops init base cands c j ≤
      candidateMean I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
        (rawBase I f C n base) c (copy I f n c j) (cands c j) / W +
      missCharge I f C n normal ops init base negate positive slack fingerprint L c j (W := W) :=
  add_le_add_right (outside_le I f C n normal ops init base negate positive slack fingerprint L uses c j) _

def charge (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  candidateMean I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
    (rawBase I f C n base) c (copy I f n c j) (cands c j) / W +
  missCharge I f C n normal ops init base negate positive slack fingerprint L c j (W := W)

/-- The original sender's opening gap with the actual candidate list in
the root repair and the physical heavy-leaf and threshold events in its charge. -/
theorem public_bound (dummy : Word (F := F) n)
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (repair : ∀ c j m, some m ∈ (V19RootCoverage.preRootLaw I f C n normal
      (physicalOps I f C n ops) (rawInit I f n init) (rawBase I f C n base)
      c (copy I f n c j) (W := W)).support →
      V19RootRepairBound.LocalBounds I f C n normal (rawBase I f C n base) c (copy I f n c j)
        negate m (cands c j m)) :
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (V19RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n
          (charge I f C n normal ops init base negate positive slack fingerprint L (W := W))/2)/2 +
      2 * V19OrderedPublic.forcedAverage I f n
        (V19PublicRecordingBound.lossBound I f C n normal ops init base negate cands repair) := by
  apply (V19PublicRecordingBound.public_bound I f C n normal ops init base negate cands repair L positive dummy uses).trans
  have avg : V19OrderedPublic.forcedAverage I f n (planCharge I f C n normal ops init base cands) ≤
      V19OrderedPublic.forcedAverage I f n
        (charge I f C n normal ops init base negate positive slack fingerprint L (W := W)) := by
    unfold V19OrderedPublic.forcedAverage
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ =>
      planCharge_le I f C n normal ops init base negate positive slack fingerprint L uses c j
  gcongr

end
end OwfCommit.V19CandidateCharge
