import V19HeavyRetainedTrial
import V19HeavyWorkspaceContinuation

/-! The public clock fixes the source-to-mask interval for any sender
posterior. The stopped retained call therefore reads the checked report. -/
namespace OwfCommit.V19HeavyClockedOpening

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open NativeTape.Reader NativeTreeProtocol V19PrivateStopping SourceStopExecution SourceStopExecution.Recorder
open V19RetainedWorkspace V19HeavyHistoryWorkspace
open scoped Classical
noncomputable section

open private OwfCommit.V19ParentCountingLaw.step_clock from V19ParentCountingLaw
open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
open private OwfCommit.V19SourceMiss.lookahead from V19SourceMiss

section Clock

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private theorem drive_clock (words : List Message) (j : ℕ) (p : Option (Row D)) {q : Row D}
    (seen : some q ∈ (V19ParentCountingLaw.drive D R n j words p).support) :
    ∃ x, p = some x ∧ q.transcript.length = x.transcript.length + words.length := by
  induction words generalizing j p with
  | nil =>
    have eq : some q = p := by simpa [V19ParentCountingLaw.drive,PMF.support_pure] using seen
    exact ⟨q,eq.symm,by simp⟩
  | cons word words ih =>
    rw [V19ParentCountingLaw.drive] at seen
    obtain ⟨mid,live,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨y,rfl,clock⟩ := ih (j+1) mid seen
    obtain ⟨x,rfl,before⟩ := OwfCommit.V19ParentCountingLaw.step_clock D R n j word live
    exact ⟨x,rfl,by rw [clock,before,List.length_cons]; omega⟩

theorem freshJobs_clock (work : Jobs) (j : ℕ) (p : Option (Row D)) {q : Row D}
    (seen : some q ∈ (V19ParentCountingLaw.freshJobs D R n work j p).support) :
    ∃ x, p = some x ∧ q.transcript.length = x.transcript.length + clock work := by
  rw [← V19ParentCountingLaw.freshJobs_eq] at seen
  obtain ⟨words,drawn,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  simpa only [V19ParentJobCoins.wordLaw_length work drawn] using drive_clock D R n words j p seen

end Clock

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
private abbrev Sites := Fin (V19ProtectedMiss.sitesAt I f n)
private abbrev Ix := Fin (V19ProtectedMiss.indicesAt n)
private abbrev Seed (b : ℕ) := Fin (2^V19SourceExtraction.fingerprintBits (d n) b)
variable (normal : (A I f).normal n = true)
  {W T count padded estimates seeds indices fingerprints : ℕ}
  [NeZero W] [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
  {Ω E : Type} [Fintype Ω] [Fintype E]
private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints
variable (ops : Copy I f n → Transcript → C.Control →
    Operations count padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Bits (F.width n)) C.memory)

local notation "D₀" => (OwfCommit.V19HeavyCutLaw.recording I f C n normal ops init base (W := W))
local notation "R₀" => (V19Abort.rule I.wire f)
local notation "sourceClock" => (V19FreshParent.sourceCut I.wire f n normal)
local notation "maskClock" => (V19PreKeyExecution.boundary (A I f) n)

/-- The adaptive mask has the native pre-key clock for any sender
posterior on a row at the public source boundary. -/
theorem toMask_clock (c : Comp I f n) (i : Copy I f n) {p : Row (D₀ c)}
    (clocked : p.transcript.length = sourceClock i) {m : V19HeavyCutLaw.Masked I f C n normal ops init base c (W := W)}
    (seen : some m ∈ (V19HeavyCutLaw.toMask I f C n normal ops init base c i (some p) (W := W)).support) :
    m.transcript.length = maskClock i := by
  rw [V19HeavyCutLaw.toMask] at seen
  obtain ⟨last,parents,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases last with _ | last
  · simp [V19RootCoverage.sendAtMask] at seen
  · obtain ⟨z,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases z with _ | ⟨packet,ctrl,state⟩
    · cases same
    · cases Option.some.inj same
      obtain ⟨prior,same,clock⟩ := freshJobs_clock (D₀ c) R₀ n (V19ParentJobCoins.jobs I.wire f n normal i)
        (sourceClock i) (some p) parents
      obtain rfl := Option.some.inj same
      rw [clock,clocked,V19SourceClock.preKey_split I.wire f n normal i]
      rfl

variable (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
local notation "finish₀" => (V19HeavyCutLaw.finish I f C n normal ops init base positive L negate (W := W))

/-- Every measured opening follows a verified native path through the
same public source cut. The posterior need not come from `sourceLaw`. -/
theorem finish_report (c : Comp I f n) (i : Copy I f n) {p : Row (D₀ c)}
    (clocked : p.transcript.length = sourceClock i) {q : V19SampledWitness.Report C (F.width n)}
    (seen : some q ∈ (finish₀ c i (some p)).support) :
    V19SampledWitness.Valid I f C R₀ n i positive q ∧ ∃ t mask key,
      p.transcript <+: t ∧ t.length = maskClock i ∧ (t ++ [(mask,key)]) <+: q.transcript := by
  obtain ⟨m,hm,returned⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  cases m with
  | none => simp [V19HeavyCutLaw.reports] at returned
  | some m =>
    obtain ⟨⟨st,r⟩,hout,hq⟩ := (PMF.mem_support_map_iff _ _ _).mp returned
    dsimp only at hq
    subst r
    obtain ⟨p',same,earlier,_⟩ := V19HeavyCutLaw.toMask_prefix I f C n normal ops init base c i hm
    obtain rfl := Option.some.inj same
    obtain ⟨key,extended⟩ := V19SourceMiss.lookahead_prefix I f (D₀ c) R₀ n i normal L negate positive W
      _ _ _ _ _ _ hout
    exact ⟨V19LookaheadWitness.successful I f (D₀ c) R₀ n i normal L negate positive W _ _ _ _ _ _ hout,
      m.transcript,m.packet,key,earlier,toMask_clock I f C n normal ops init base c i clocked hm,extended⟩

/-- One acceptance flag and the total native decoders agree with each
protected site's observation on all finished report atoms. -/
theorem observation_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c))
    (clocked : p.transcript.length = sourceClock i) (site : Sites I f n) :
    ((finish₀ c i (some p)).map (V19HeavyFreshTrial.encode I f n i normal)).map
        (fun x => V19HeavyValidOpenings.projected I f n x site) =
      (finish₀ c i (some p)).map (fun q => V19HeavyReportCount.observation I f n i normal q site) := by
  let μ := finish₀ c i (some p)
  rw [PMF.map_comp]
  unfold PMF.map
  rw [← PMF.bindOnSupport_eq_bind μ,← PMF.bindOnSupport_eq_bind μ]
  apply congrArg (PMF.bindOnSupport μ)
  funext r seen
  apply congrArg PMF.pure
  cases r with
  | none => rfl
  | some q =>
    obtain ⟨valid,t,mask,key,_,clock,extended⟩ := finish_report I f C n normal ops init base positive L negate c i clocked seen
    exact (V19HeavyValidOpenings.projected_encode I f n R₀ i normal positive (some q)
      (mask := mask) clock (by rintro _ ⟨⟩; exact valid) (by rintro _ ⟨⟩; exact ⟨key,extended⟩) site).trans
      (V19HeavyFreshTrial.observation_encode I f n i normal (some q) site)

section Terminal

open V19HeavyValidOpenings
open private OwfCommit.V19RetainedWorkspace.layout from V19RetainedWorkspace

local notation "Opened" => V19HeavyFreshTrial.Opened I f n
variable (J : Instrument (V19HeavyFreshTrial.Opened I f n) C.memory)
variable (b : ℕ) {width estimateCount : ℕ}

private abbrev Single := Operations (V19ProtectedMiss.sitesAt I f n) width
  (C.memory * InstrumentDilation.workspace J) estimateCount (2^V19SourceExtraction.fingerprintBits (d n) b)
  (V19ProtectedMiss.indicesAt n) (2^b) (Bits (d n))

/-- Install the same global checked-opening flag and both protected
source decoders on the supplied finite instrument, including padded ranks. -/
def nativeReadout (single : Single I f C n J b (width := width) (estimateCount := estimateCount)) :
    Single I f C n J b (width := width) (estimateCount := estimateCount) :=
  { single with
    lookahead := V19TrialDilation.forward J
    accepted := basisAccepted I f n J id
    index := basisIndex I f n J id
    image := basisImage I f n J id
    fingerprint := V19LoggedFingerprint.fingerprint (d n) b }

variable (slots ref : ℕ) [NeZero slots]
  (single : Single I f C n J b (width := width) (estimateCount := estimateCount))
  (estimate : Instrument (Option (Fin estimateCount)) C.memory)

local notation "R₊" => (cyclic J slots ref (nativeReadout I f C n J b single) estimate)
local notation "coordinates" => (Prod.fst ∘ OwfCommit.V19RetainedWorkspace.layout J slots ref 0)

def basisObservation (site : Sites I f n) (z : Fin (dim J slots ref)) : Option (Ix n × Bits (d n)) :=
  if R₊.accepted z then some (R₊.index site z,R₊.image site z) else none

private theorem observation_basis (site : Sites I f n) (z : Fin (dim J slots ref)) :
    basisObservation I f C n J b slots ref single estimate site z =
      projected I f n ((V19TrialDilation.readLabel J (coordinates z)).join) site := by
  rfl

def fingerprintAt (g : Seed (d := d) n b) : Option (Ix n × Bits (d n)) → Record (V19ProtectedMiss.indicesAt n) (2^b) :=
  Option.map fun (z,y) => (z,V19LoggedFingerprint.fingerprint (d n) b g y)

private theorem physical_read (site : Sites I f n) (pad : V19ProtectedMiss.sitesAt I f n ≤ width)
    (g : Seed (d := d) n b) :
    R₊.read ⟨site.val,site.isLt.trans_le pad⟩ g =
      fingerprintAt (d := d) n b g ∘ basisObservation I f C n J b slots ref single estimate site := by
  funext z
  simp only [Operations.read,site.isLt,dite_eq_left,Function.comp_apply,basisObservation,fingerprintAt]
  by_cases ok : R₊.accepted z = true
  · rw [ite_eq_left ok,ite_eq_left ok]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

variable (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (blankData : Fin C.memory) (i : Copy I f n) (t : Transcript) (ctrl : C.Control)
local notation "factoryBase" => (fun i t m c (_ : Raw (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) => factory i t m c)
local notation "D₁" => (OwfCommit.V19HeavyCutLaw.recording I f C n normal ops init factoryBase (W := W))
local notation "readRow" => (V19HeavyRetainedTrial.row I f C n normal factory W t ctrl J ops init slots ref)
local notation "reports" => (V19HeavyCutLaw.finish I f C n normal ops init factoryBase positive L negate (W := W))

variable {calls : ℕ} [Nonempty (Fin calls)] [Nonempty (Fin width)]
local instance : Nonempty (Seed (d := d) n b) := ⟨⟨0,by positivity⟩⟩
private abbrev Capture := V19SourceCapture.Capture calls width (dim J slots ref) estimateCount
  (2^V19SourceExtraction.fingerprintBits (d n) b) (V19ProtectedMiss.indicesAt n) (2^b)

omit [Nonempty (Fin calls)] [Nonempty (Fin width)] in
private theorem observation_of_terminal
    (out : Capture I f C n J b slots ref (calls := calls) (width := width) (estimateCount := estimateCount))
    (clocked : t.length = sourceClock i) (c : Comp I f n) (saved : (D₁ c).Memory) (site : Sites I f n)
    (whole : (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (Quantum.basis (Quantum.rotate R₊.lookahead ρ)).map
          (fun z => (V19TrialDilation.readLabel J (coordinates z)).join)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (V19HeavyFreshTrial.encode I f n i normal))) :
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (Quantum.basis (Quantum.rotate R₊.lookahead ρ)).map
          (basisObservation I f C n J b slots ref single estimate site)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => V19HeavyReportCount.observation I f n i normal q site)) := by
  cases term : out.terminal with
  | none => rfl
  | some payload =>
    obtain ⟨e,ρ⟩ := payload
    rw [term] at whole
    dsimp only at whole ⊢
    let project := fun x => projected I f n x site
    have sites := congrArg (PMF.map project) whole
    rw [PMF.map_comp] at sites
    have law := observation_law I f C n normal ops init factoryBase positive L negate c i (readRow c saved ρ) clocked site
    refine Eq.trans ?_ (sites.trans law)
    exact congrArg (fun decoder => (Quantum.basis (Quantum.rotate R₊.lookahead ρ)).map decoder)
      (funext (observation_basis I f C n J b slots ref single estimate site))

/-- At the physical stop, the actual accepted index and image have the
same law as the selected checked report on the sender's reduced state. -/
theorem stopped_observation (fits : calls ≤ slots) (reference : Fin ref) (initial : State C.memory)
    (out : Capture I f C n J b slots ref (calls := calls) (width := width) (estimateCount := estimateCount))
    (seen : out ∈ (V19SourceCapture.measure (T := calls)
      (cyclic J slots ref (nativeReadout I f C n J b single) estimate)
      (V19HeavyHistoryWorkspace.initialized J slots ref reference initial)).support)
    (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (V19HeavyPreparation.instrument I f C n normal factory positive L negate blankData W i t ctrl) σ)
    (clocked : t.length = sourceClock i) (c : Comp I f n) (saved : (D₁ c).Memory) (site : Sites I f n) :
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (Quantum.basis (Quantum.rotate R₊.lookahead ρ)).map
          (basisObservation I f C n J b slots ref single estimate site)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => V19HeavyReportCount.observation I f n i normal q site)) := by
  apply observation_of_terminal I f C n normal ops init positive L negate J b slots ref single estimate
    factory i t ctrl out clocked c saved site
  have law := V19HeavyRetainedTrial.terminal_law I f C n normal factory positive L negate blankData W i t ctrl J
    ops init slots ref (nativeReadout I f C n J b single) estimate fits reference initial out seen compiled c saved
  cases term : out.terminal with
  | none => rfl
  | some _ =>
    rw [term] at law
    exact law

omit [Nonempty (Fin calls)] [Nonempty (Fin width)] in
private theorem fingerprint_of_observation
    (out : Capture I f C n J b slots ref (calls := calls) (width := width) (estimateCount := estimateCount))
    (c : Comp I f n) (saved : (D₁ c).Memory) (site : Sites I f n)
    (pad : V19ProtectedMiss.sitesAt I f n ≤ width) (g : Seed (d := d) n b)
    (law : (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (Quantum.basis (Quantum.rotate R₊.lookahead ρ)).map
          (basisObservation I f C n J b slots ref single estimate site)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => V19HeavyReportCount.observation I f n i normal q site))) :
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => Quantum.law (Quantum.measure (R₊.read ⟨site.val,site.isLt.trans_le pad⟩ g))
          (Quantum.rotate R₊.lookahead ρ)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => fingerprintAt (d := d) n b g (V19HeavyReportCount.observation I f n i normal q site))) := by
  cases term : out.terminal with
  | none => rfl
  | some payload =>
    obtain ⟨e,ρ⟩ := payload
    rw [term] at law
    dsimp only at law ⊢
    rw [Quantum.measure_law,physical_read I f C n J b slots ref single estimate site pad g,← PMF.map_comp,law,PMF.map_comp]
    rfl

/-- The stopped physical Lüders read of the chosen source fingerprint
has the native checked opening law at the same source cut and saved record. -/
theorem stopped_fingerprint (fits : calls ≤ slots) (reference : Fin ref) (initial : State C.memory)
    (out : Capture I f C n J b slots ref (calls := calls) (width := width) (estimateCount := estimateCount))
    (seen : out ∈ (V19SourceCapture.measure (T := calls)
      (cyclic J slots ref (nativeReadout I f C n J b single) estimate)
      (V19HeavyHistoryWorkspace.initialized J slots ref reference initial)).support)
    (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (V19HeavyPreparation.instrument I f C n normal factory positive L negate blankData W i t ctrl) σ)
    (clocked : t.length = sourceClock i) (c : Comp I f n) (saved : (D₁ c).Memory)
    (site : Sites I f n) (pad : V19ProtectedMiss.sitesAt I f n ≤ width) (g : Seed (d := d) n b) :
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => Quantum.law (Quantum.measure (R₊.read ⟨site.val,site.isLt.trans_le pad⟩ g))
          (Quantum.rotate R₊.lookahead ρ)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => fingerprintAt (d := d) n b g (V19HeavyReportCount.observation I f n i normal q site))) :=
  fingerprint_of_observation I f C n normal ops init positive L negate J b slots ref single estimate
    factory i t ctrl out c saved site pad g
    (stopped_observation I f C n normal ops init positive L negate J b slots ref single estimate
      factory blankData i t ctrl fits reference initial out seen compiled clocked c saved site)

/-- Earlier copies may occupy retained slots and remain entangled with
the sender. The current call uses the available blank window. -/
theorem stopped_observation_window (used : ℕ) (start : Memory (dim J slots ref)) (fits : used+calls ≤ slots)
    (ready : BlankWindow J slots ref used start)
    (out : Capture I f C n J b slots ref (calls := calls) (width := width) (estimateCount := estimateCount))
    (seen : out ∈ (V19SourceCapture.measure (T := calls)
      (cyclic J slots ref (nativeReadout I f C n J b single) estimate) start).support)
    (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (V19HeavyPreparation.instrument I f C n normal factory positive L negate blankData W i t ctrl) σ)
    (clocked : t.length = sourceClock i) (c : Comp I f n) (saved : (D₁ c).Memory) (site : Sites I f n) :
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (Quantum.basis (Quantum.rotate R₊.lookahead ρ)).map
          (basisObservation I f C n J b slots ref single estimate site)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => V19HeavyReportCount.observation I f n i normal q site)) := by
  apply observation_of_terminal I f C n normal ops init positive L negate J b slots ref single estimate
    factory i t ctrl out clocked c saved site
  have law := V19HeavyRetainedTrial.terminal_law_window I f C n normal factory positive L negate blankData W i t ctrl J
    ops init slots ref (nativeReadout I f C n J b single) estimate out used start fits ready seen compiled c saved
  cases term : out.terminal with
  | none => rfl
  | some _ =>
    rw [term] at law
    exact law

/-- The actual protected coarse fingerprint law on the same shared
register after earlier copies have used part of the bank. -/
theorem stopped_fingerprint_window (used : ℕ) (start : Memory (dim J slots ref)) (fits : used+calls ≤ slots)
    (ready : BlankWindow J slots ref used start)
    (out : Capture I f C n J b slots ref (calls := calls) (width := width) (estimateCount := estimateCount))
    (seen : out ∈ (V19SourceCapture.measure (T := calls)
      (cyclic J slots ref (nativeReadout I f C n J b single) estimate) start).support)
    (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (V19HeavyPreparation.instrument I f C n normal factory positive L negate blankData W i t ctrl) σ)
    (clocked : t.length = sourceClock i) (c : Comp I f n) (saved : (D₁ c).Memory)
    (site : Sites I f n) (pad : V19ProtectedMiss.sitesAt I f n ≤ width) (g : Seed (d := d) n b) :
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => Quantum.law (Quantum.measure (R₊.read ⟨site.val,site.isLt.trans_le pad⟩ g))
          (Quantum.rotate R₊.lookahead ρ)) =
    (match out.terminal with
      | none => PMF.pure none
      | some (_,ρ) => (reports c i (some (readRow c saved ρ))).map
          (fun q => fingerprintAt (d := d) n b g (V19HeavyReportCount.observation I f n i normal q site))) :=
  fingerprint_of_observation I f C n normal ops init positive L negate J b slots ref single estimate
    factory i t ctrl out c saved site pad g
    (stopped_observation_window I f C n normal ops init positive L negate J b slots ref single estimate
      factory blankData i t ctrl used start fits ready out seen compiled clocked c saved site)

open V19HeavyWorkspaceSender V19HeavyWorkspaceContinuation
open private OwfCommit.V19HeavyPreparation.atMask from V19HeavyPreparation

/-- Applying the same observation to the actual enlarged parent and
terminal execution gives the checked report projection on its reduced row. -/
theorem lifted_observation {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
    (DL : Recording (circuit C memory opening blank)) (c : Comp I f n)
    (save : DL.Memory → (D₁ c).Memory) (p : Row DL) (clocked : p.transcript.length = sourceClock i)
    (site : Sites I f n) :
    (finishLifted C memory opening blank DL R₀ n none
      (OwfCommit.V19HeavyPreparation.atMask I f C n normal factory positive L negate blankData W i)
      (V19ParentJobCoins.jobs I.wire f n normal i) (sourceClock i) (maskClock i) (some p)).map
        (fun x => projected I f n x site) =
      (reports c i (some (reduceRow C memory opening blank DL (D₁ c) save p))).map
        (fun q => V19HeavyReportCount.observation I f n i normal q site) := by
  rw [native_finish I f C n normal factory positive L negate blankData W memory opening blank DL ops init c i save p]
  exact observation_law I f C n normal ops init factoryBase positive L negate c i _ clocked site

end Terminal

end
end OwfCommit.V19HeavyClockedOpening
