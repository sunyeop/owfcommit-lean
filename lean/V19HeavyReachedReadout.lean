import V19HeavyReachableWindow

/-! The large native experiment selects the right padded trial from its
reached public row. The original continuation reads the same capture's
private log and the marginal of its actual posterior. -/
namespace OwfCommit.V19HeavyReachedReadout

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open SourceStopExecution SourceStopExecution.Recorder V19PublicKey V19PrivateStopping V19KeyInjection
open V19HeavyWorkspaceSender V19HeavyPrefixWorkspace V19RetainedWorkspace
open V19NativeCoverage V19FreshParent
open scoped Classical
noncomputable section
set_option maxRecDepth 1800

section Tree

variable (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)

set_option backward.isDefEq.respectTransparency false in
/-- A public tree enumerates reports, not posteriors. The lift preserves
each native outcome and report, even on branches of zero Born weight. -/
theorem successors_eq (tape : Tape A n) (j : ℕ) (p : Coordinate C) :
    successors (circuit C memory opening blank) A n R tape j p = successors C A n R tape j p := by
  unfold successors
  ext q
  constructor <;> intro h
  · obtain ⟨o,_,seen⟩ := Finset.mem_biUnion.mp h
    have report : ((circuit C memory opening blank).send j p.1 p.2).report o = (C.send j p.1 p.2).report o := rfl
    refine Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,?_⟩
    rcases sent : (C.send j p.1 p.2).report o with _ | ⟨m,c⟩
    · simp [report.trans sent] at seen
    · simp only [report.trans sent] at seen
      simpa only [sent] using seen
  · obtain ⟨o,_,seen⟩ := Finset.mem_biUnion.mp h
    have report : ((circuit C memory opening blank).send j p.1 p.2).report o = (C.send j p.1 p.2).report o := rfl
    refine Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,?_⟩
    rcases sent : (C.send j p.1 p.2).report o with _ | ⟨m,c⟩
    · simp [sent] at seen
    · simp only [sent] at seen
      simpa only [report.trans sent] using seen

theorem fixed_eq (tape : Tape A n) (j : ℕ) :
    fixed (circuit C memory opening blank) A n R tape j = fixed C A n R tape j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fixed,fixed,ih]
    apply congrArg (Finset.biUnion _)
    funext p
    exact successors_eq C memory opening blank A n R tape j p

theorem tree_eq (j : ℕ) :
    tree (circuit C memory opening blank) A n R j = tree C A n R j := by
  unfold tree
  simp_rw [fixed_eq C memory opening blank A n R]
  rfl

end Tree

open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
open private OwfCommit.V19ParentCountingLaw.choose from V19ParentCountingLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
private abbrev Sites := V19ProtectedMiss.sitesAt I f n
private abbrev Indices := V19ProtectedMiss.indicesAt n
private abbrev Seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]
local notation "F₀" => (V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W)
local notation "J₀" => (V19HeavySharedRecorder.instrument I f C n normal factory positive L negate blank W)
local notation "anchor" => (V19HeavyCommonWorkspace.atPrefix F₀ none)

variable (b : ℕ) (slots ref : ℕ) [NeZero slots] (reference : Fin ref)
local notation "C₊" => (V19HeavySharedRecorder.circuit I f C n normal factory positive L negate blank W slots ref reference)
local notation "R₀" => (V19Abort.rule I.wire f)
local notation "clock" => (sourceCut I.wire f n normal)

variable {padded estimates T : ℕ} [Nonempty (Fin padded)] [Nonempty (Fin T)]
local instance : Nonempty (Fin (Seeds (d := d) n b)) := ⟨⟨0,by positivity⟩⟩
private abbrev Raw := V19RawSource.Raw T padded estimates (Seeds (d := d) n b) (Indices n) (2^b)
variable (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : Copy I f n → Transcript → C.Control →
    V19HeavyCyclicOperations.Repair (d := d) n b (estimates := estimates) (padded := padded) (C.memory *
      InstrumentDilation.workspace (V19HeavyCommonWorkspace.atPrefix
        (V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W) none)))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))

local notation "nativeRoot" => (fun i t m c (_ : Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates)) => factory i t m c)
local notation "ops₊" => (V19HeavyCyclicOperations.operations I f C n normal factory positive L negate blank W b slots ref reference estimate repair)
local notation "root₊" => (V19HeavyReachableWindow.rootFamily I f C n normal factory positive L negate blank W b slots ref nativeRoot)
local notation "D₊" => (OwfCommit.V19HeavyCutLaw.recording I f C₊ n normal ops₊ init root₊ (W := W))
local notation "before₊" => (V19HeavyCapturedCut.before I f C₊ n normal ops₊ init root₊ (W := W))

/-- Each reached enlarged row selects a real prefix from the original
sender's tree, without any coupling assumption on earlier posteriors. -/
theorem before_mem (c : Comp I f n) (i : Copy I f n) (p : Row (D₊ c))
    (seen : some p ∈ (before₊ c i).support) : (p.transcript,p.control) ∈ tree C (A I f) n R₀ (clock i) := by
  have found := V19HeavyPrefixWorkspace.before_mem I f C₊ n normal ops₊ init root₊ c i p seen
  rw [show tree C₊ (A I f) n R₀ (clock i) = tree C (A I f) n R₀ (clock i) from
    tree_eq C (retainedLayout anchor slots ref) (Layout.product C.output (retainedCount anchor slots ref))
      (retainedBlank anchor slots ref reference) (A I f) n R₀ (clock i)] at found
  exact found

theorem before_clock (c : Comp I f n) (i : Copy I f n) {p : Row (D₊ c)}
    (seen : some p ∈ (before₊ c i).support) : p.transcript.length = clock i := by
  let physical := physicalOps I f C₊ n ops₊
  let initial := rawInit I f n init (sites := Sites I f n)
  let base := rawBase I f C₊ n root₊ (sites := Sites I f n)
  let choose := OwfCommit.V19ParentCountingLaw.choose I f C₊ n normal physical initial base c (W := W)
  obtain ⟨leaf,_,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  exact (V19PendingPrefix.supported (D₊ c) (A I f) n R₀ choose (componentActive (A I f) n c)
    (V19FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i)) _ live).1

section Observation

variable (prefixOps : Copy I f n → Transcript → C.Control →
  Operations (Sites I f n) padded C.memory estimates (Seeds (d := d) n b) (Indices n) (2^b) (Bits (d n)))

local notation "D₀" => (OwfCommit.V19HeavyCutLaw.recording I f C n normal prefixOps init nativeRoot (W := W))
local notation "finish₀" => (V19HeavyCutLaw.finish I f C n normal prefixOps init nativeRoot positive L negate (W := W))
local notation "handoff₊" => (V19HeavyCapturedCut.handoff I f C₊ n normal ops₊ init root₊ (W := W))

private abbrev Capture := V19SourceCapture.Capture T padded (dim anchor slots ref) estimates
  (Seeds (d := d) n b) (Indices n) (2^b)
private abbrev Observed := Option (Fin (Indices n) × Bits (d n))

/-- Keep the actual transcript, sender control, and complete private
record while tracing out the quantum workspaces. -/
def reduceSourceRow (c : Comp I f n) (q : Row (D₊ c)) : Row (D₀ c) :=
  ⟨q.transcript,q.control,(retainedLayout anchor slots ref).reducedState q.state,q.memory⟩

/-- Keep the actual native transcript, control, and full classical
capture, tracing out only the quantum workspaces in its live posterior. -/
def reducedHandoff (c : Comp I f n) (i : Copy I f n) (p : Row (D₊ c)) (out : Capture
    (d := d) I f C n normal factory positive L negate blank W b slots ref (T := T) (padded := padded) (estimates := estimates)) :
    Option (Row (D₀ c)) :=
  (handoff₊ c i p out).map (reduceSourceRow I f C n normal factory positive L negate blank W b slots ref reference
    estimate repair init prefixOps c)

private def savedAt (c : Comp I f n) (i : Copy I f n) (p : Row (D₊ c)) (out : Capture
    (d := d) I f C n normal factory positive L negate blank W b slots ref (T := T) (padded := padded) (estimates := estimates)) :
    (D₀ c).Memory :=
  {p.memory with sources := Function.update p.memory.sources i (V19RawSource.blank (V19RawSource.rawLog out))}

/-- Read the actual accepted index and image in the global fresh basis. -/
def physicalObservation (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (site : Fin (Sites I f n))
    (out : Capture (d := d) I f C n normal factory positive L negate blank W b slots ref
      (T := T) (padded := padded) (estimates := estimates)) : PMF (Observed (d := d) n) :=
  let op := ops₊ i t ctrl
  match out.terminal with
  | none => PMF.pure none
  | some (_,ρ) => (Quantum.basis (Quantum.rotate op.lookahead ρ)).map
      (fun z => if op.accepted z then some (op.index site z,op.image site z) else none)

/-- Every actual capture on a reached source row has the native
observation law on its own projected posterior and saved record. -/
theorem observation (c : Comp I f n) (i : Copy I f n) (p : Row (D₊ c))
    (seen : some p ∈ (before₊ c i).support) (fits : clock i*T+T ≤ slots)
    (out : Capture (d := d) I f C n normal factory positive L negate blank W b slots ref
      (T := T) (padded := padded) (estimates := estimates))
    (recorded : out ∈ (V19SourceCapture.measure (T := T) (ops₊ i p.transcript p.control) ⟨true,p.state⟩).support)
    (site : Fin (Sites I f n)) :
    physicalObservation I f C n normal factory positive L negate blank W b slots ref reference estimate repair
      i p.transcript p.control site out =
      (finish₀ c i (reducedHandoff I f C n normal factory positive L negate blank W b slots ref reference
        estimate repair init prefixOps c i p out)).map (fun q => V19HeavyReportCount.observation I f n i normal q site) := by
  let J := J₀ i p.transcript p.control
  let single := V19HeavyCyclicOperations.single I f C n b J (repair i p.transcript p.control)
  let saved := savedAt I f C n normal factory positive L negate blank W b slots ref reference estimate repair init prefixOps c i p out
  have mem := before_mem I f C n normal factory positive L negate blank W b slots ref reference estimate repair init c i p seen
  have compiled := V19HeavySharedRecorder.supported_law I f C n normal factory positive L negate blank W i p.transcript p.control mem
  have ready := V19HeavyReachableWindow.before_window I f C n normal factory positive L negate blank W b slots ref reference estimate repair init nativeRoot c i seen
  have clocked := before_clock I f C n normal factory positive L negate blank W b slots ref reference estimate repair init c i seen
  have law := V19HeavyClockedOpening.stopped_observation_window I f C n normal prefixOps init positive L negate J b slots ref single
    (estimate i p.transcript p.control) factory blank i p.transcript p.control (clock i*T) ⟨true,p.state⟩ fits ready
    out recorded compiled clocked c saved site
  cases term : out.terminal with
  | none =>
    have missing : reducedHandoff I f C n normal factory positive L negate blank W b slots ref reference
        estimate repair init prefixOps c i p out = none := by
      unfold reducedHandoff V19HeavyCapturedCut.handoff
      rw [term]
      rfl
    rw [missing,V19HeavyCapturedCut.finish_none I f C n normal prefixOps init nativeRoot positive L negate c i]
    simp [physicalObservation,term,PMF.pure_map,V19HeavyReportCount.observation]
  | some pair =>
    obtain ⟨e,ρ⟩ := pair
    rw [term] at law
    have state : (retainedLayout anchor slots ref).reducedState ρ = V19HeavyRetainedRead.sender J slots ref 0 ρ :=
      V19HeavyWorkspaceContinuation.retained_sender J slots ref 0 ρ
    have rowEq : reducedHandoff I f C n normal factory positive L negate blank W b slots ref reference
        estimate repair init prefixOps c i p out = some
          (V19HeavyRetainedTrial.row I f C n normal factory W p.transcript p.control J prefixOps init slots ref c saved ρ) := by
      unfold reducedHandoff V19HeavyCapturedCut.handoff
      rw [term]
      change some (⟨p.transcript,p.control,(retainedLayout anchor slots ref).reducedState ρ,saved⟩ : Row (D₀ c)) = _
      rw [state]
      rfl
    rw [rowEq]
    unfold physicalObservation
    rw [term]
    exact law

private theorem bind_on_support {U V : Type*} (μ : PMF U) (f g : U → PMF V)
    (agree : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  rw [← PMF.bindOnSupport_eq_bind μ f,← PMF.bindOnSupport_eq_bind μ g]
  exact congrArg (PMF.bindOnSupport μ) (funext fun x => funext (agree x))

/-- Start with the actual enlarged before-source law. The physical
stopped observation and the reflected report from the actual projected
source-cut law agree at the selected site, including all prefix aborts. -/
theorem source_observation (c : Comp I f n) (i : Copy I f n)
    (enabled : componentActive (A I f) n c i = true) (fits : clock i*T+T ≤ slots) (site : Fin (Sites I f n)) :
    ((before₊ c i).bind fun prior => prior.elim (PMF.pure none) (fun p =>
      (V19SourceCapture.measure (T := T) (ops₊ i p.transcript p.control) ⟨true,p.state⟩).bind
        (physicalObservation I f C n normal factory positive L negate blank W b slots ref reference estimate repair
          i p.transcript p.control site))) =
    ((V19HeavyCutLaw.sourceLaw I f C₊ n normal ops₊ init root₊ c i (W := W)).map
      (Option.map (reduceSourceRow I f C n normal factory positive L negate blank W b slots ref reference
        estimate repair init prefixOps c))).bind
      (fun q => (finish₀ c i q).map (fun report => V19HeavyReportCount.observation I f n i normal report site)) := by
  rw [PMF.bind_map,V19HeavyCapturedCut.sourceLaw_eq I f C₊ n normal ops₊ init root₊ c i enabled,PMF.bind_bind]
  apply bind_on_support
  intro p seen
  cases p with
  | none => simp [V19HeavyCapturedCut.capture,V19HeavyCapturedCut.finish_none,PMF.pure_map,V19HeavyReportCount.observation]
  | some p =>
    simp only [Option.elim_some,V19HeavyCapturedCut.capture,PMF.bind_map]
    apply bind_on_support
    intro out recorded
    exact observation I f C n normal factory positive L negate blank W b slots ref reference estimate repair init
      prefixOps c i p seen fits out recorded site

end Observation

end
end OwfCommit.V19HeavyReachedReadout
