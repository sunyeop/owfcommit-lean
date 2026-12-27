import OwfCommit.Recording.HeavySources.CapturedCut
import OwfCommit.Recording.HeavySources.ReportCount

/-! Count the missed source tags in the actual report issued after a native
source measurement, keeping its log and stopping posterior paired. -/
namespace OwfCommit.HeavyCapturedReport

open NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey PrivateStopping
open NativeCoverage CausalIH
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.ParentCountingLaw.guarded from OwfCommit.Binding.SecondPhase.ParentCountingLaw
open private OwfCommit.SubtreeTupleLaw.expect_mono_support from OwfCommit.Trees.SubtreeTupleLaw
open private OwfCommit.HeavyCapturedCut.count_none from OwfCommit.Recording.HeavySources.CapturedCut

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev sites := ProtectedMiss.sitesAt I f n
private abbrev indices := ProtectedMiss.indicesAt n
private abbrev slack := TreeSourceExtraction.heavySlack n
private abbrev seeds (b : ℕ) := 2^TreeSourceExtraction.fingerprintBits (d n) b
private abbrev fingerprint := LoggedFingerprint.fingerprint (d n)

variable (normal : (A I f).normal n = true) (b : ℕ)
  {W T padded estimates : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := RawSource.Raw T padded estimates (seeds (d := d) n b) (indices n) (2^b)

variable (ops : Copy I f n → Transcript → C.Control → SourceStopExecution.Recorder.Operations
    (sites I f n) padded C.memory estimates (seeds (d := d) n b) (indices n) (2^b) (Bits (d n)))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates) →
    Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)

local notation "physical" => (physicalOps I f C n ops)
local notation "initial" => (rawInit I f n init (sites := sites I f n))
local notation "root" => (rawBase I f C n base (sites := sites I f n))
local notation "D₀" => (OwfCommit.ParentCountingLaw.guarded I f C n normal physical initial root (W := W))
local notation "before₀" => (HeavyCapturedCut.before I f C n normal ops init base (W := W))
local notation "handoff₀" => (HeavyCapturedCut.handoff I f C n normal ops init base (W := W))
local notation "source₀" => (HeavyCutLaw.sourceLaw I f C n normal ops init base (W := W))
local notation "finish₀" => (HeavyCutLaw.finish I f C n normal ops init base positive L negate (W := W))

/-- A single actual source measurement and its continued report contribute
the number of missed tags, counted against the protected pre-source wire. -/
def tagAtPrefix (c : Fin (J I f n)) (i : Copy I f n) : Option (Row (D₀ c)) → ℝ≥0∞
  | none => 0
  | some p => expect (SourceCapture.measure (T := T) (ops i p.transcript p.control) ⟨true,p.state⟩)
      fun out => expect (finish₀ c i (handoff₀ c i p out))
        (HeavyReportCount.tagCount I f n i normal b (RawSource.rawLog out) p.transcript)

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
private theorem tagCount_append (i : Copy I f n)
    (raw : Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
    (t suffix : Transcript) (report : Option (SampledWitness.Report C (F.width n)))
    (clock : SourceCompletion.boundary I.wire f n normal i ≤ t.length) :
    HeavyReportCount.tagCount I f n i normal b raw (t ++ suffix) report =
      HeavyReportCount.tagCount I f n i normal b raw t report := by
  simp only [HeavyReportCount.tagCount,HeavyReportCount.tagMiss,MaskCandidates.heavyTable,
    MaskCandidates.protected_append I.wire f n normal i t suffix clock]

private theorem capturedMiss_le (c : Fin (J I f n)) (i : Copy I f n)
    (enabled : componentActive (A I f) n c i = true) (p : Option (Row (D₀ c)))
    (reached : p ∈ (before₀ c i).support) :
    HeavyCapturedCut.capturedMiss I f C n normal ops init base positive (fingerprint (d := d) n b)
      L negate c i p ≤ tagAtPrefix I f C n normal b ops init base positive L negate c i p := by
  cases p with
  | none => exact le_rfl
  | some p =>
    unfold HeavyCapturedCut.capturedMiss tagAtPrefix
    apply OwfCommit.SubtreeTupleLaw.expect_mono_support
    intro out hout
    let hand := handoff₀ c i p out
    have live : hand ∈ (source₀ c i).support := by
      rw [HeavyCapturedCut.sourceLaw_eq I f C n normal ops init base c i enabled]
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      refine ⟨some p,reached,?_⟩
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨out,hout,rfl⟩
    change expect (finish₀ c i hand) _ ≤ expect (finish₀ c i hand) _
    apply OwfCommit.SubtreeTupleLaw.expect_mono_support
    intro report seen
    cases report with
    | none =>
      exact (OwfCommit.HeavyCapturedCut.count_none I f C n normal positive i _).le.trans zero_le
    | some report =>
      cases cut : hand with
      | none =>
        rw [cut,HeavyCapturedCut.finish_none] at seen
        simp at seen
      | some q =>
        rw [cut] at live seen
        have same : q.transcript = p.transcript := by
          unfold hand at cut
          unfold HeavyCapturedCut.handoff at cut
          cases term : out.terminal <;> simp [term] at cut
          cases cut
          rfl
        obtain ⟨valid,t,mask,key,earlier,clock,extended⟩ :=
          HeavyCutLaw.finish_report I f C n normal ops init base positive L negate c i live seen
        rw [same] at earlier
        obtain ⟨suffix,appended⟩ := earlier
        have sourceClock := HeavyCutLaw.source_clock I f C n normal ops init base c i live
        rw [same] at sourceClock
        let raw := RawSource.rawLog out
        have count := HeavyReportCount.count_le I f n i normal b (ExchangeGrammar.rule I.wire f)
          positive raw t mask (some report) clock (fun r h => by cases h; exact valid)
          (fun r h => by cases h; exact ⟨key,extended⟩)
        rw [← appended, MaskCandidates.saved_append I.wire f n normal i (slack n)
          (fingerprint (d := d) n b) raw p.transcript suffix sourceClock.ge,
          tagCount_append I f C n normal b i raw p.transcript suffix (some report) sourceClock.ge] at count
        exact count

/-- The operational heavy-miss term is bounded by the expected number of
missed tags drawn from the same source stop and its continued report. -/
theorem heavyMiss_le (c : Fin (J I f n)) (j : Fin (s I f n)) :
    let i := MarkedDecomposition.componentCopies (A I f) n c j
    ENNReal.ofReal (RecordedBindingBound.heavyMiss I f C n normal ops init base negate positive
      (fingerprint (d := d) n b) L c j (W := W)) ≤
      expect (before₀ c i) (tagAtPrefix I f C n normal b ops init base positive L negate c i) := by
  dsimp only
  let i := MarkedDecomposition.componentCopies (A I f) n c j
  have enabled : componentActive (A I f) n c i = true := by
    change decide ((((A I f).copies.pair n) (((A I f).copies.pair n).symm (c,j))).1 = c) = true
    simp
    rfl
  rw [HeavyCapturedCut.heavyMiss_eq]
  exact OwfCommit.SubtreeTupleLaw.expect_mono_support _ (capturedMiss_le I f C n normal b ops init base
    positive L negate c i enabled)

end
end OwfCommit.HeavyCapturedReport
