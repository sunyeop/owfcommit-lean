import V19HeavyCyclicOperations
import V19HeavyClockedOpening

/-! A public round consumes at most the length of one source recording.
Ordinary sends and the retained root recorder leave the bank untouched. -/
namespace OwfCommit.V19HeavyReachableWindow

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening RecorderInstrument
open SourceRootReadout SourceStopExecution SourceStopExecution.Recorder PrefixExecution
open V19RetainedWorkspace V19HeavyHistoryWorkspace V19HeavyWorkspaceSender V19PrivateStopping
open scoped Classical ENNReal
noncomputable section

section Bank

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (slots ref : ℕ)
private abbrev Dim := dim J slots ref
private abbrev layout := retainedLayout J slots ref

private theorem blank_smul (j : Fin slots) (ρ : Operator (Dim J slots ref)) (a : ℝ)
    (ready : BlankAt J slots ref j ρ) : BlankAt J slots ref j (a • ρ) := by
  intro p q off
  simp [Matrix.smul_apply,ready p q off]

private theorem branch_blank {Y : Type} [Fintype Y] (K : Instrument Y (Dim J slots ref)) (y : Y)
    (j : Fin slots) (carry : ∀ k, Carries J slots ref j j (K.kraus y k))
    (ρ : Operator (Dim J slots ref)) (ready : BlankAt J slots ref j ρ) :
    BlankAt J slots ref j (branchOperator K y ρ) := by
  intro p q off
  unfold branchOperator
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => conjugate_blank J slots ref (carry k) ρ ready p q off

theorem lifted_branch_blank {Y : Type} [Fintype Y] (K : Instrument Y d) (y : Y)
    (j : Fin slots) (ρ : Operator (Dim J slots ref)) (ready : BlankAt J slots ref j ρ) :
    BlankAt J slots ref j (branchOperator (instrument (layout J slots ref) K) y ρ) :=
  branch_blank J slots ref (instrument (layout J slots ref) K) y j
    (fun k => onData_carries J slots ref j (K.kraus y k)) ρ ready

/-- A reached ordinary sender action leaves each workspace slot blank
whenever that slot was blank in the preceding state. -/
theorem action_blank {Control : Type} (send : Action Control d) (ρ : State (Dim J slots ref))
    {m : Message} {c : Control} {σ : State (Dim J slots ref)}
    (live : some (m,c,σ) ∈ ((action (layout J slots ref) send).run ρ).support)
    (j : Fin slots) (ready : BlankAt J slots ref j ρ.density) : BlankAt J slots ref j σ.density := by
  let a := action (layout J slots ref) send
  obtain ⟨o,seen,h⟩ := (PMF.mem_support_map_iff _ _ _).mp live
  change (a.report o).map (fun (m,c) => (m,c,a.posterior ρ o)) = some (m,c,σ) at h
  rcases ho : a.report o with _ | ⟨x,y⟩
  · rw [ho] at h
    cases h
  · rw [ho,Option.map_some] at h
    have σeq : a.posterior ρ o = σ :=
      congrArg (fun p : Message × (Control × State (Dim J slots ref)) => p.2.2) (Option.some.inj h)
    subst σ
    let weight := (a.outcomeLaw ρ o).toReal
    have nz : weight ≠ 0 := (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp seen) (PMF.apply_ne_top _ _)).ne'
    have branch := lifted_branch_blank J slots ref send.instrument o j ρ.density ready
    have wp := a.weighted_posterior ρ o
    change weight • (a.posterior ρ o).density = branchOperator (instrument (layout J slots ref) send.instrument) o ρ.density at wp
    have post : (a.posterior ρ o).density = weight⁻¹ • branchOperator (instrument (layout J slots ref) send.instrument) o ρ.density := by
      have scaled := congrArg (fun x : Operator (Dim J slots ref) => weight⁻¹ • x) wp
      change weight⁻¹ • (weight • (a.posterior ρ o).density) = _ at scaled
      rw [← mul_smul,inv_mul_cancel₀ nz,one_smul] at scaled
      exact scaled
    rw [post]
    exact blank_smul J slots ref j _ _ branch

/-- Lift the actual root preparation, estimate, trial, reversal and
repair independently. The root recorder never consumes a source slot. -/
def liftPlan {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y] (P : Plan Ω E Y d) :
    Plan Ω E Y (Dim J slots ref) where
  root := instrument (layout J slots ref) P.root
  estimate ω := instrument (layout J slots ref) (P.estimate ω)
  trial ω := instrument (layout J slots ref) (P.trial ω)
  reverse ω y := instrument (layout J slots ref) (P.reverse ω y)
  repair ω e y := instrument (layout J slots ref) (P.repair ω e y)

private theorem unit_injective {p : ℕ} : Function.Injective (unitReference (d := p)) := by
  intro ρ σ eq
  ext a b : 1
  exact congrArg (fun M : JointOperator p 1 => M (a,0) (b,0)) eq

variable {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y] (P : Plan Ω E Y d)

private theorem cycle_blank (ω : Ω) (z : E × Option Y) (j : Fin slots) (ρ : Operator (Dim J slots ref))
    (ready : BlankAt J slots ref j ρ) : BlankAt J slots ref j (branchOperator ((liftPlan J slots ref P).cycle ω) z ρ) := by
  rcases z with ⟨e,y⟩
  have eq := (liftPlan J slots ref P).cycle_branch ω e y (unitReference ρ)
  rw [Plan.terminal_branch] at eq
  simp only [unitReference_branch] at eq
  rw [unit_injective eq]
  exact lifted_branch_blank J slots ref (P.repair ω e y) () j _
    (lifted_branch_blank J slots ref (P.reverse ω y) () j _
      (lifted_branch_blank J slots ref (P.trial ω) y j _
        (lifted_branch_blank J slots ref (P.estimate ω) e j ρ ready)))

private theorem cycles_blank (ω : Ω) (k : ℕ) (h : History E Y k) (j : Fin slots)
    (ρ : Operator (Dim J slots ref)) (ready : BlankAt J slots ref j ρ) :
    BlankAt J slots ref j (branchOperator ((liftPlan J slots ref P).runCycles ω k) h ρ) := by
  induction k generalizing ρ with
  | zero =>
    cases h
    let K := (liftPlan J slots ref P).runCycles ω 0
    have eq := (unitReference_branch K () ρ).symm.trans ((liftPlan J slots ref P).prefix_zero_branch ω (unitReference ρ))
    rwa [unit_injective eq]
  | succ k ih =>
    obtain ⟨z,h⟩ := h
    let K := (liftPlan J slots ref P).runCycles ω (k+1)
    have eq := (unitReference_branch K (z,h) ρ).symm.trans
      ((liftPlan J slots ref P).prefix_succ_branch ω k z h (unitReference ρ))
    simp only [unitReference_branch] at eq
    rw [unit_injective eq]
    exact ih h _ (cycle_blank J slots ref P ω z j ρ ready)

/-- Its real uniformly stopped branch preserves all surviving slot
coherences and the exact blank support, before any normalization. -/
theorem root_blank (W : ℕ) [NeZero W] (z : StoppedOutcome Ω E Y W) (j : Fin slots)
    (ρ : Operator (Dim J slots ref)) (ready : BlankAt J slots ref j ρ) :
    BlankAt J slots ref j (branchOperator ((liftPlan J slots ref P).liveStopped W) z ρ) := by
  rcases z with ⟨ω,k,h,e⟩
  have eq := (liftPlan J slots ref P).liveStopped_branch W ω k h e (unitReference ρ)
  rw [Plan.liveStoppedAt_branch] at eq
  simp only [unitReference_branch] at eq
  have equal := congrArg (fun M : JointOperator (Dim J slots ref) 1 => M.submatrix (fun a => (a,0)) (fun a => (a,0))) eq
  change branchOperator ((liftPlan J slots ref P).liveStopped W) ⟨ω,k,h,e⟩ ρ =
    (W : ℝ)⁻¹ • branchOperator ((liftPlan J slots ref P).estimate ω) e
      (branchOperator ((liftPlan J slots ref P).runCycles ω k.val) h
        (branchOperator ((liftPlan J slots ref P).root) ω ρ)) at equal
  rw [equal]
  exact blank_smul J slots ref j _ _ (lifted_branch_blank J slots ref (P.estimate ω) e j _
    (cycles_blank J slots ref P ω k.val h j _ (lifted_branch_blank J slots ref P.root ω j ρ ready)))

theorem root_posterior_blank (W : ℕ) [NeZero W] (j : Fin slots) (ρ : State (Dim J slots ref))
    {z : StoppedOutcome Ω E Y W} {σ : State (Dim J slots ref)}
    (read : (z,σ) ∈ (V19RecorderInstrument.measured ((liftPlan J slots ref P).liveStopped W) ρ).support)
    (ready : BlankAt J slots ref j ρ.density) : BlankAt J slots ref j σ.density := by
  rw [V19RecorderInstrument.measured_posterior _ _ read]
  exact blank_smul J slots ref j _ _ (root_blank J slots ref P W z j _ ready)

end Bank

section Global

open V19PublicKey V19NativeCoverage V19FreshParent TwoPhaseCommitment V19KeyInjection
open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
open private OwfCommit.V19OrderedRecorder.postAction from V19OrderedRecorder
open private OwfCommit.V19ParentCountingLaw.choose from V19ParentCountingLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]
local notation "F₀" => (V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W)
local notation "J₀" => (V19HeavySharedRecorder.instrument I f C n normal factory positive L negate blank W)
private abbrev baseInstrument := V19HeavyCommonWorkspace.atPrefix F₀ none
local notation "anchor" => (baseInstrument I f C n normal factory positive L negate blank W)

variable (b : ℕ) (slots ref : ℕ) [NeZero slots] (reference : Fin ref)
local notation "C₊" => (V19HeavySharedRecorder.circuit I f C n normal factory positive L negate blank W slots ref reference)

private abbrev sites := V19ProtectedMiss.sitesAt I f n
private abbrev ix := V19ProtectedMiss.indicesAt n
private abbrev seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b
variable {padded estimates T : ℕ} [Nonempty (Fin padded)] [Nonempty (Fin T)]
local instance : Nonempty (Fin (seeds (d := d) n b)) := ⟨⟨0,by positivity⟩⟩
private abbrev Raw := V19RawSource.Raw T padded estimates (seeds (d := d) n b) (ix n) (2^b)
variable (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : Copy I f n → Transcript → C.Control →
    V19HeavyCyclicOperations.Repair (d := d) n b (estimates := estimates) (padded := padded) (C.memory *
      InstrumentDilation.workspace (baseInstrument I f C n normal factory positive L negate blank W)))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (root : Copy I f n → Transcript → Message → C.Control →
    Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates) → Plan Ω E (Bits (F.width n)) C.memory)

local notation "ops₊" => (V19HeavyCyclicOperations.operations I f C n normal factory positive L negate blank W b slots ref reference estimate repair)

def rootFamily : Copy I f n → Transcript → Message → C.Control → Raw (d := d) n b
    (T := T) (padded := padded) (estimates := estimates) → Plan Ω E (Bits (F.width n)) (dim anchor slots ref) :=
  fun i t m c log => liftPlan anchor slots ref (root i t m c log)

local notation "root₊" => (rootFamily I f C n normal factory positive L negate blank W b slots ref root)
local notation "physical" => (physicalOps I f C₊ n ops₊)
local notation "initial" => (rawInit I f n init (sites := sites I f n))
local notation "plan" => (rawBase I f C₊ n root₊ (sites := sites I f n))
local notation "sourceClock" => (V19OrderedRecorder.SourceClock.native I.wire f n normal)
local notation "R₀" => (V19Abort.rule I.wire f)
variable (component : Comp I f n)
local notation "active" => (componentActive (A I f) n component)
local notation "D₀" => (OwfCommit.V19HeavyCutLaw.recording I f C₊ n normal ops₊ init root₊ component (W := W))
local notation "choose" => (OwfCommit.V19ParentCountingLaw.choose I f C₊ n normal physical initial plan component (W := W))

omit [NeZero slots] in
private theorem shrink (ρ : State (dim anchor slots ref)) {used next : ℕ} (le : used ≤ next)
    (ready : BlankWindow anchor slots ref used ⟨true,ρ⟩) : BlankWindow anchor slots ref next ⟨true,ρ⟩ :=
  fun j fits => ready j (by omega)

omit [NeZero slots] in
/-- All copy-specific padding uses identical register coordinates, not
just a common numerical bound on their dimensions. -/
theorem blank_context (i : Copy I f n) (t : Transcript) (c : C.Control) (used : ℕ)
    (ρ : State (dim anchor slots ref)) :
    BlankWindow (J₀ i t c) slots ref used ⟨true,ρ⟩ ↔ BlankWindow anchor slots ref used ⟨true,ρ⟩ := Iff.rfl

private theorem source_capture (i : Copy I f n) (j used : ℕ) (which : (sourceClock).tick i = j)
    (enabled : active i = true) (p : Row (D₀)) {mem : (D₀).Memory} {m : Message} {σ : State (dim anchor slots ref)}
    (ready : BlankWindow anchor slots ref used ⟨true,p.state⟩)
    (live : some (m,mem,σ) ∈ (((D₀).capture j p.transcript p.control p.memory).run p.state).support) :
    BlankWindow anchor slots ref (used+T) ⟨true,σ⟩ := by
  rw [← which] at live
  change some (m,mem,σ) ∈ ((V19SourceAbort.capture (F := F) (W := W) (A I f) n sourceClock active physical
    ((sourceClock).tick i) p.transcript p.control p.memory).run p.state).support at live
  rw [V19SourceAbort.capture_at (A I f) n sourceClock active physical i enabled] at live
  unfold V19SourceCapture.handoff at live
  rw [PMF.map_comp,V19RawSource.measure_withoutHeavy] at live
  obtain ⟨out,seen,found⟩ := (PMF.mem_support_map_iff _ _ _).mp live
  cases term : out.terminal with
  | none => simp [Function.comp_apply,V19SourceAbort.handoffReport,V19SourceInstrument.splitHandoff,term] at found
  | some terminal =>
    obtain ⟨e,ρ⟩ := terminal
    have observed := congrArg (fun x : Option (Message × ((D₀).Memory × State (dim anchor slots ref))) =>
      x.map (fun v => v.2.2)) found
    simp only [Function.comp_apply,V19SourceAbort.handoffReport,V19SourceInstrument.splitHandoff,term,Option.map_some] at observed
    have same : ρ = σ := Option.some.inj observed
    subst σ
    have window := measure_blank (J₀ i p.transcript p.control) slots ref (ops₊ i p.transcript p.control) 0
      (cyclic_locality ..) used ⟨true,p.state⟩ ready seen term
    intro k fits
    exact window k (by have := out.stop.isLt; omega)

private theorem capture_window (j used : ℕ) (p : Row (D₀)) {m : Message} {mem : (D₀).Memory}
    {σ : State (dim anchor slots ref)} (ready : BlankWindow anchor slots ref used ⟨true,p.state⟩)
    (live : some (m,mem,σ) ∈ (((D₀).capture j p.transcript p.control p.memory).run p.state).support) :
    BlankWindow anchor slots ref (used+T) ⟨true,σ⟩ := by
  by_cases off : (V19OrderedRecorder.sourceAt (A I f) n sourceClock j).any active = false
  · rw [V19SourceAbort.capture_idle (A I f) n sourceClock active physical initial plan some j off p] at live
    have read : some (m,mem,σ) = some ([],p.memory,p.state) := (PMF.mem_support_pure_iff _ _).mp live
    have eq : σ = p.state := congrArg (fun v => v.2.2) (Option.some.inj read)
    rw [eq]
    exact shrink I f C n normal factory positive L negate blank W slots ref _ (Nat.le_add_right used T) ready
  · cases hit : V19OrderedRecorder.sourceAt (A I f) n sourceClock j with
    | none => simp [hit] at off
    | some i =>
      have enabled : active i = true := by simpa [hit] using off
      exact source_capture I f C n normal factory positive L negate blank W b slots ref reference estimate repair init root component
        i j used (V19OrderedRecorder.sourceAt_some (A I f) n sourceClock hit) enabled p ready live

private theorem emitBefore_window (j used : ℕ) (p : Row (D₀)) (e : Emission (D₀))
    (ready : BlankWindow anchor slots ref used ⟨true,p.state⟩)
    (live : some e ∈ (emitBefore (D₀) j p).support) :
    BlankWindow anchor slots ref (used+T) ⟨true,e.state⟩ := by
  obtain ⟨pre,seen,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  rcases pre with _ | ⟨msg,mem,ρ⟩
  · simp [PMF.support_pure] at live
  · obtain ⟨sent,born,same⟩ := (PMF.mem_support_map_iff _ _ _).mp live
    rcases sent with _ | ⟨packet,control,σ⟩
    · cases same
    · cases Option.some.inj same
      have capture := capture_window I f C n normal factory positive L negate blank W b slots ref reference estimate repair init root
        component j used p ready seen
      intro a fits
      exact action_blank anchor slots ref (C.send j p.transcript p.control) ρ born a (capture a fits)

private theorem post_window (j used : ℕ) (p : Row (D₀)) (e : Emission (D₀))
    {m : Message} {mem : (D₀).Memory} {ρ : State (dim anchor slots ref)}
    (ready : BlankWindow anchor slots ref used ⟨true,e.state⟩)
    (live : some (m,mem,ρ) ∈ ((OwfCommit.V19OrderedRecorder.postAction (F := F) (W := W) (A I f) n active plan some
      j p.transcript e.digest e.control e.memory).run e.state).support) : BlankWindow anchor slots ref used ⟨true,ρ⟩ := by
  by_cases off : (scheduled (A I f) n (j+1)).any active = false
  · rw [V19OrderedRecorder.post_idle (A I f) n active plan some j off p.transcript e.digest e.control e.memory e.state] at live
    have eq : some (m,mem,ρ) = some ([],e.memory,e.state) := (PMF.mem_support_pure_iff _ _).mp live
    have same : ρ = e.state := congrArg (fun q => q.2.2) (Option.some.inj eq)
    rw [same]
    exact ready
  · cases hit : scheduled (A I f) n (j+1) with
    | none => simp [hit] at off
    | some i =>
      have enabled : active i = true := by simpa [hit] using off
      simp only [OwfCommit.V19OrderedRecorder.postAction,hit,ite_eq_left enabled,V19ScheduledRecorder.captureAction_run] at live
      obtain ⟨⟨z,σ⟩,seen,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp live
      have same : σ = ρ := congrArg (fun q => q.2.2) (Option.some.inj eq)
      rw [← same]
      intro a fits
      exact root_posterior_blank anchor slots ref
        (root i p.transcript e.digest e.control (V19RawSource.erase (e.memory.sources i))) W a e.state seen (ready a fits)

private theorem emit_window (j used : ℕ) (p : Row (D₀)) (e : Emission (D₀))
    (ready : BlankWindow anchor slots ref used ⟨true,p.state⟩)
    (live : some e ∈ (emit (D₀) j p).support) :
    BlankWindow anchor slots ref (used+T) ⟨true,e.state⟩ := by
  change some e ∈ ((emitBefore (D₀) j p).bind
    (afterEmission (D₀) j p (OwfCommit.V19OrderedRecorder.postAction (F := F) (W := W) (A I f) n active plan some))).support at live
  obtain ⟨pre,seen,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  rcases pre with _ | pre
  · simp [afterEmission,PMF.support_pure] at live
  · obtain ⟨out,returned,same⟩ := (PMF.mem_support_map_iff _ _ _).mp live
    rcases out with _ | ⟨m,mem,ρ⟩
    · cases same
    · cases Option.some.inj same
      exact post_window I f C n normal factory positive L negate blank W b slots ref reference estimate repair init root component
        j (used+T) p pre (emitBefore_window I f C n normal factory positive L negate blank W b slots ref reference
          estimate repair init root component j used p pre ready seen) returned

/-- Every reached row in the actual guarded sender still has a blank
window. Charging `T` per public exchange is enough even when several
copies have already left their dirty workspaces in the physical memory. -/
theorem pruned_window (tape : Tape (A I f) n) (j : ℕ) {p : Row (D₀)}
    (live : some p ∈ ((pruned (D₀) (A I f) n R₀ choose tape active).run j).support) :
    BlankWindow anchor slots ref (j*T) ⟨true,p.state⟩ := by
  induction j generalizing p with
  | zero =>
    have eq : p = first (D₀) := by simpa [pruned,Process.run,PMF.pure_map,PMF.support_pure] using live
    subst p
    change BlankWindow anchor slots ref (0*T) ⟨true,(retainedCircuit C anchor slots ref reference).initial⟩
    rw [Nat.zero_mul,retainedCircuit_initial]
    exact initialized_blank anchor slots ref reference C.initial
  | succ j ih =>
    rw [Process.run] at live
    obtain ⟨prior,seen,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
    rcases prior with _ | prior
    · simp [Process.advance,PMF.support_pure] at live
    · obtain ⟨out,emitted,read⟩ := (PMF.mem_support_map_iff _ _ _).mp live
      rcases out with _ | e
      · cases read
      · let t := prior.transcript ++ [(e.digest,wire (A I f) n R₀ tape prior.transcript e.digest)]
        have state : p.state = e.state := by
          by_cases ok : (R₀).valid n t = true
          · have ans : answer (D₀) n R₀ prior.transcript e
                (wire (A I f) n R₀ tape prior.transcript e.digest) = some ⟨t,e.control,e.state,e.memory⟩ :=
              ite_eq_left ok
            change keep (D₀) (next (D₀) (A I f) n R₀ choose tape j prior (some e) active) = some p at read
            simp only [next,ans,Option.map_some,keep] at read
            split at read
            · exact congrArg (fun q : Row (D₀) => q.state) (Option.some.inj read).symm
            · cases read
          · have ans : answer (D₀) n R₀ prior.transcript e
                (wire (A I f) n R₀ tape prior.transcript e.digest) = none := ite_eq_right ok
            change keep (D₀) (next (D₀) (A I f) n R₀ choose tape j prior (some e) active) = some p at read
            simp [next,ans,keep] at read
        rw [state,Nat.succ_mul]
        exact emit_window I f C n normal factory positive L negate blank W b slots ref reference estimate repair init root component
          j (j*T) prior e (ih seen) emitted

/-- The actual law immediately before the selected source recorder has
the unused window. No per-cut blank assumption is needed. -/
theorem before_window (i : Copy I f n) {p : Row (D₀)}
    (live : some p ∈ (V19HeavyCapturedCut.before I f C₊ n normal ops₊ init root₊ component i (W := W)).support) :
    BlankWindow (J₀ i p.transcript p.control) slots ref (sourceCut I.wire f n normal i*T) ⟨true,p.state⟩ := by
  obtain ⟨leaf,_,found⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  exact pruned_window I f C n normal factory positive L negate blank W b slots ref reference estimate repair init root component
    (V19FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i)) _ found

end Global

end
end OwfCommit.V19HeavyReachableWindow
