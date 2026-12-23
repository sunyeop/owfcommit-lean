import V19HeavyCutLaw

/-! Disintegrate the source-cut law at the physical recorder instrument.
A live capture supplies its raw log and its own posterior to the continuation. -/
namespace OwfCommit.V19HeavyCapturedCut

open PrefixExecution NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey V19NativeCoverage
open V19PrivateStopping V19CausalIH
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19ParentCountingLaw.guarded OwfCommit.V19ParentCountingLaw.choose from V19ParentCountingLaw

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



open private OwfCommit.V19RawSource.report from V19RawSource
open V19SourceCapture V19SourceInstrument

local notation "S₀" => (V19HeavyCutLaw.sourceLaw I f C n normal ops init base (W := W))

/-- Guarded transcript immediately before the selected source measurement. -/
def before (c : Fin (J I f n)) (i : Copy I f n) : PMF (Option (Row (D₀ c))) :=
  (PMF.uniformOfFintype (LeafPast I.wire f n normal i)).bind fun leaf =>
    (pruned (D₀ c) (A I f) n R₀ (choose₀ c)
      (V19FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i))
      (componentActive (A I f) n c)).run (sourceCut I.wire f n normal i)

local notation "B₀" => (before I f C n normal ops init base (W := W))
private abbrev Capt := V19SourceCapture.Capture T padded C.memory estimates seeds indices fingerprints

/-- Keep the posterior paired with the log that produced it. -/
def handoff (c : Fin (J I f n)) (i : Copy I f n) (p : Row (D₀ c)) (out : Capt (T := T)
    (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
    (fingerprints := fingerprints) C) : Option (Row (D₀ c)) :=
  out.terminal.map fun u => {p with state := u.2, memory := {p.memory with
    sources := Function.update p.memory.sources i (V19RawSource.blank (V19RawSource.rawLog out))}}

local notation "handoff₀" => (handoff I f C n normal ops init base (W := W))

/-- The actual recording instrument on a pre-source row. -/
def capture (c : Fin (J I f n)) (i : Copy I f n) : Option (Row (D₀ c)) → PMF (Option (Row (D₀ c)))
  | none => PMF.pure none
  | some p => (V19SourceCapture.measure (T := T) (ops i p.transcript p.control) ⟨true,p.state⟩).map
      (handoff₀ c i p)

local notation "capture₀" => (capture I f C n normal ops init base (W := W))

theorem capture_eq (c : Fin (J I f n)) (i : Copy I f n) (enabled : componentActive (A I f) n c i = true) :
    V19FreshParent.captureSource I.wire f (D₀ c) n normal i = capture₀ c i := by
  funext p
  cases p with
  | none => rfl
  | some p =>
    unfold V19FreshParent.captureSource capture
    let clock := V19OrderedRecorder.SourceClock.native I.wire f n normal
    have law := V19RawSource.capture_raw (T := T) (A I f) n clock (componentActive (A I f) n c)
      ops i enabled p.transcript p.control p.memory p.state
    change (((V19SourceAbort.capture (A I f) n clock (componentActive (A I f) n c) physical
      (clock.tick i) p.transcript p.control p.memory).run p.state).map _) = _
    dsimp only
    rw [law,← V19SourceInstrument.measured_eq_capture (T := T) (ops i p.transcript p.control)
      ⟨true,p.state⟩,PMF.map_comp,PMF.map_comp]
    congr 1
    funext out
    dsimp only [Function.comp_apply,OwfCommit.V19RawSource.report,handoff]
    cases (V19SourceInstrument.readCapture out).terminal <;> rfl

theorem sourceLaw_eq (c : Fin (J I f n)) (i : Copy I f n) (enabled : componentActive (A I f) n c i = true) :
    S₀ c i = (B₀ c i).bind (capture₀ c i) := by
  unfold V19HeavyCutLaw.sourceLaw before
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext leaf
  unfold sourceRows
  rw [capture_eq I f C n normal ops init base c i enabled]

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool)

local notation "finish₀" => (V19HeavyCutLaw.finish I f C n normal ops init base positive L negate (W := W))
private abbrev σ := V19SourceExtraction.heavySlack n
private abbrev count := V19HeavyCutLaw.missCount I f C n normal positive (σ n)
private abbrev sets (i : Copy I f n) (t : Transcript) (raw : Raw (T := T) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) :=
  V19MaskCandidates.saved (sites := sites) I.wire f n normal i (σ n) fingerprint t raw

local notation "count₀" => (count I f C n normal positive)
local notation "sets₀" => (sets I f n normal fingerprint (sites := sites))

theorem finish_none (c : Fin (J I f n)) (i : Copy I f n) :
    finish₀ c i none = PMF.pure none := by
  simp [V19HeavyCutLaw.finish,V19HeavyCutLaw.toMask,V19SubtreeTupleLaw.freshJobs_none,
    V19RootCoverage.sendAtMask,V19HeavyCutLaw.reports]

private theorem count_none (i : Copy I f n) (lists : ℕ → Finset Message) : count₀ i lists none = 0 := by
  unfold count V19HeavyCutLaw.missCount
  apply Finset.sum_eq_zero
  intro id _
  change (if V19SourceMiss.heavyMiss I f R₀ n i normal positive _ _ _ none then (1 : ℝ≥0∞) else 0) = 0
  simp [V19SourceMiss.heavyMiss]

/-- Conditional on the pre-source row, run the recorder once, then use its
posterior to sample the measured report and its log to test the missed sites. -/
def capturedMiss (c : Fin (J I f n)) (i : Copy I f n) : Option (Row (D₀ c)) → ℝ≥0∞
  | none => 0
  | some p => expect (V19SourceCapture.measure (T := T) (ops i p.transcript p.control) ⟨true,p.state⟩)
      fun out => expect (finish₀ c i (handoff₀ c i p out))
        (count₀ i (sets₀ i p.transcript (V19RawSource.rawLog out)))

open private OwfCommit.V19HeavyCutLaw.atRow OwfCommit.V19HeavyCutLaw.saved from V19HeavyCutLaw

/-- This equality uses the actual distribution of protected prefixes, including
their abort mass, before the stop time or the subsequent mask is drawn. -/
theorem heavyMiss_eq (c : Fin (J I f n)) (j : Fin (s I f n)) :
    let i := V19MarkedDecomposition.componentCopies (A I f) n c j
    ENNReal.ofReal (V19RecordedBindingBound.heavyMiss I f C n normal ops init base negate positive
      fingerprint L c j (W := W)) =
      expect (B₀ c i) (capturedMiss I f C n normal ops init base positive fingerprint L negate c i) := by
  dsimp only
  let i := V19MarkedDecomposition.componentCopies (A I f) n c j
  have enabled : componentActive (A I f) n c i = true := by
    change decide ((((A I f).copies.pair n) (((A I f).copies.pair n).symm (c,j))).1  = c) = true
    simp
    rfl
  rw [V19HeavyCutLaw.heavyMiss_eq, sourceLaw_eq I f C n normal ops init base c i enabled,expect_bind]
  apply congrArg (expect _)
  funext p
  cases p with
  | none =>
    simp only [capture,capturedMiss,expect_pure,finish_none]
    exact count_none I f C n normal positive i _
  | some p =>
    simp only [capture,capturedMiss,expect_map]
    apply congrArg (expect _)
    funext out
    cases term : out.terminal with
    | none =>
      simp only [handoff,term,Option.map_none,finish_none,expect_pure]
      rw [count_none I f C n normal positive]
      exact count_none I f C n normal positive i _
    | some v =>
      simp only [handoff,term,Option.map_some,OwfCommit.V19HeavyCutLaw.atRow,Option.elim_some]
      apply congrArg (expect _)
      apply congrArg (V19HeavyCutLaw.missCount I f C n normal positive (σ n) i)
      change sets₀ i p.transcript (V19RawSource.erase (Function.update p.memory.sources i
        (V19RawSource.blank (V19RawSource.rawLog out)) i)) = sets₀ i p.transcript _
      rw [Function.update_self]
      rfl

end
end OwfCommit.V19HeavyCapturedCut

