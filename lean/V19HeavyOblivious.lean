import V19FreshParent
import V19LookaheadWitness
import V19HeavyCutLaw

/-! Public sender continuations and a root plan chosen without the source
log leave the unrelated classical recording memory passive. -/
namespace OwfCommit.V19HeavyOblivious

open NativeSenderOpening ProverInstruments TwoPhaseCommitment RecorderInstrument V19RecorderInstrument
open V19PrivateStopping V19KeyInjection V19OrderedArrival V19PublicKey V19ResampledTrial
open scoped Classical

noncomputable section

section Source

variable {F : NativeTargetHash.Family} {C : Circuit} {W T sites padded estimates seeds indices fingerprints : ℕ}
  {Image : Type} [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
  (A : Schedule) (n : ℕ) (clock : V19OrderedRecorder.SourceClock A n) (active : Active A n)
  (ops : Fin (A.copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)

private abbrev Mem := V19OrderedRecorder.Memory F A n W
  (V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites)

private def sourceView {M : Type} : Option (Message × (M × State C.memory)) → Option (Message × State C.memory) :=
  Option.map fun x => (x.1,x.2.2)

/-- The source factory sees the transcript and sender control. The old
capture memory enters only when the freshly observed log is saved. -/
theorem source_capture_eq (i : Fin (A.copies.count n)) (enabled : active i = true)
    (t : Transcript) (c : C.Control) (σ : State C.memory)
    (old new : Mem (F := F) (W := W) (T := T) (sites := sites) (padded := padded) (estimates := estimates)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints) A n) :
    ((V19SourceAbort.capture (F := F) (W := W) A n clock active ops (clock.tick i) t c old).run σ).map sourceView =
      ((V19SourceAbort.capture (F := F) (W := W) A n clock active ops (clock.tick i) t c new).run σ).map sourceView := by
  simp only [V19SourceAbort.capture_at A n clock active ops i enabled,PMF.map_comp]
  apply congrArg (fun fn => (V19SourceCapture.handoff (T := T) (ops i t c) ⟨true,σ⟩).map fn)
  funext y
  simp only [Function.comp_apply,V19SourceAbort.handoffReport,sourceView]
  cases (V19SourceInstrument.splitHandoff y).2 <;> rfl

end Source

section Parent

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (tape : Tape A n)

def replaceRow (mem : D.Memory) : Option (Row D) → Option (Row D) := Option.map fun p => {p with memory := mem}

theorem ordinary_replace (j : ℕ) (p : Option (Row D)) (mem : D.Memory) :
    (V19OrderedSuffix.ordinary A n D R tape j p).map (replaceRow D mem) =
      V19OrderedSuffix.ordinary A n D R tape j (replaceRow D mem p) := by
  cases p with
  | none => simp [V19OrderedSuffix.ordinary,replaceRow,PMF.pure_map]
  | some p =>
    simp only [V19OrderedSuffix.ordinary,replaceRow,Option.map_some,PMF.map_comp]
    apply congrArg (fun fn => ((C.send j p.transcript p.control).run p.state).map fn)
    funext out
    rcases out with _ | ⟨msg,c,σ⟩
    · rfl
    · simp only [Function.comp_apply,answer]
      split <;> rfl

/-- The actual native parent interval commutes with changing only the
stored source memory. Ordinary abort, transcript and posterior agree. -/
theorem interval_replace (j : ℕ) (p : Option (Row D)) (mem : D.Memory) (k : ℕ) :
    (V19OrderedSuffix.interval A n D R tape j p k).map (replaceRow D mem) =
      V19OrderedSuffix.interval A n D R tape j (replaceRow D mem p) k := by
  induction k with
  | zero => simp [V19OrderedSuffix.interval,PMF.pure_map]
  | succ k ih =>
    simp only [V19OrderedSuffix.interval,PMF.map_bind]
    rw [← ih,PMF.bind_map]
    apply congrArg (PMF.bind (V19OrderedSuffix.interval A n D R tape j p k))
    funext q
    exact ordinary_replace D A n R tape (j+k) q mem

abbrev Mask := V19PostMaskCut.Masked C D.Memory

def replaceMask (mem : D.Memory) : Option (Mask D) → Option (Mask D) :=
  Option.map fun p => {p with memory := mem}

def atMask (j : ℕ) : Option (Row D) → PMF (Option (Mask D))
  | none => PMF.pure none
  | some p => V19PostMaskCut.sendMask j p.transcript (p.control,p.state) p.memory

theorem atMask_replace (j : ℕ) (p : Option (Row D)) (mem : D.Memory) :
    (atMask D j p).map (replaceMask D mem) = atMask D j (replaceRow D mem p) := by
  cases p with
  | none => simp [atMask,replaceRow,replaceMask,PMF.pure_map]
  | some p =>
    simp only [atMask,replaceRow,replaceMask,Option.map_some,V19PostMaskCut.sendMask,PMF.map_comp]
    apply congrArg (fun fn => ((C.send j p.transcript p.control).run p.state).map fn)
    funext out
    cases out <;> rfl

/-- The parent interval and emitted mask together carry exactly the
replaced private memory, on the same original physical path law. -/
theorem parentMask_replace (j : ℕ) (p : Option (Row D)) (mem : D.Memory) (k : ℕ) :
    ((V19OrderedSuffix.interval A n D R tape j p k).bind (atMask D (j+k))).map (replaceMask D mem) =
      (V19OrderedSuffix.interval A n D R tape j (replaceRow D mem p) k).bind (atMask D (j+k)) := by
  rw [PMF.map_bind,← interval_replace D A n R tape j p mem k,PMF.bind_map]
  apply congrArg (PMF.bind (V19OrderedSuffix.interval A n D R tape j p k))
  funext q
  exact atMask_replace D (j+k) q mem

end Parent

section Jobs

open V19ParentCountingLaw NativeTape.Reader

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private theorem step_replace (j : ℕ) (reply : Message) (p : Option (Row D)) (mem : D.Memory) :
    (step D R n j reply p).map (replaceRow D mem) = step D R n j reply (replaceRow D mem p) := by
  cases p with
  | none => simp [V19ParentCountingLaw.step,replaceRow,PMF.pure_map]
  | some p =>
    simp only [V19ParentCountingLaw.step,replaceRow,Option.map_some,PMF.map_comp]
    apply congrArg (fun fn => ((C.send j p.transcript p.control).run p.state).map fn)
    funext out
    rcases out with _ | ⟨msg,control,state⟩
    · rfl
    · simp only [Function.comp_apply,answer]
      split <;> split <;> rfl

private theorem drive_replace (j : ℕ) (replies : List Message) (p : Option (Row D)) (mem : D.Memory) :
    (drive D R n j replies p).map (replaceRow D mem) = drive D R n j replies (replaceRow D mem p) := by
  induction replies generalizing j p with
  | nil => simp [drive,PMF.pure_map]
  | cons reply replies ih =>
    simp only [drive,PMF.map_bind]
    rw [← step_replace D R n j reply p mem,PMF.bind_map]
    apply congrArg (PMF.bind (step D R n j reply p))
    funext q
    exact ih (j+1) q

theorem freshJobs_replace (jobs : Jobs) (j : ℕ) (p : Option (Row D)) (mem : D.Memory) :
    (freshJobs D R n jobs j p).map (replaceRow D mem) = freshJobs D R n jobs j (replaceRow D mem p) := by
  simp only [← freshJobs_eq,PMF.map_bind]
  apply congrArg (PMF.bind (V19ParentJobCoins.wordLaw jobs))
  funext replies
  exact drive_replace D R n j replies p mem

theorem jobsMask_replace (jobs : Jobs) (j cut : ℕ) (p : Option (Row D)) (mem : D.Memory) :
    ((freshJobs D R n jobs j p).bind (atMask D cut)).map (replaceMask D mem) =
      (freshJobs D R n jobs j (replaceRow D mem p)).bind (atMask D cut) := by
  rw [PMF.map_bind,← freshJobs_replace D R n jobs j p mem,PMF.bind_map]
  apply congrArg (PMF.bind (freshJobs D R n jobs j p))
  funext q
  exact atMask_replace D cut q mem

end Jobs

section Lookahead

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f

variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

private abbrev digest := V19BranchExecution.answerAt (A I f) n i

variable (idle : ∀ p : Row D, emit D (digest I f n i) p =
  ((C.send (digest I f n i) p.transcript p.control).run p.state).map
    (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩))
  (t : Transcript) (mask : Message) (c : C.Control) (σ : State C.memory) (old new : D.Memory)

include idle in
/-- At a fixed tape the unfiltered terminal keeps the same transcript,
control and full conditional quantum state after changing recorder memory. -/
theorem terminal_memory_eq (tape : Tape (A I f) n) :
    V19OrderedFresh.unfilteredTerminal I f D R n i tape (some ⟨t,⟨mask,c,σ,old⟩⟩) =
      V19OrderedFresh.unfilteredTerminal I f D R n i tape (some ⟨t,⟨mask,c,σ,new⟩⟩) := by
  let prior := t ++ [(mask,wire (A I f) n R tape t mask)]
  have keyReply (m : D.Memory) : complete D (A I f) n R tape (some ⟨t,⟨mask,c,σ,m⟩⟩) =
      if R.valid n prior then some (⟨prior,c,σ,m⟩ : Row D) else none := rfl
  unfold V19OrderedFresh.unfilteredTerminal
  rw [keyReply old,keyReply new]
  by_cases live : R.valid n prior = true
  · simp only [live,ite_true]
    rw [idle ⟨prior,c,σ,old⟩,idle ⟨prior,c,σ,new⟩,PMF.bind_map,PMF.bind_map]
    apply congrArg (PMF.bind ((C.send (digest I f n i) prior c).run σ))
    funext out
    rcases out with _ | ⟨word,control,state⟩
    · rfl
    · let next := prior ++ [(word,wire (A I f) n R tape prior word)]
      have position (m : D.Memory) : V19RecordingTransfer.unfilteredPosition D (A I f) n R tape
          ⟨prior,c,σ,m⟩ (some ⟨word,control,state,m⟩) =
          if R.valid n next then some (⟨tape,next,control,state⟩ : Position C (R.protocol (A I f).copies.protocol) n)
          else none := by
        simp only [V19RecordingTransfer.unfilteredPosition,Option.bind_some,answer]
        dsimp only [next]
        split <;> rfl
      simp only [Function.comp_apply,Option.map_some,position]
  · simp [live]

include idle in
theorem sample_memory_eq :
    V19SampledWitness.sample I f R n i normal L negate positive D ⟨t,⟨mask,c,σ,old⟩⟩ =
      V19SampledWitness.sample I f R n i normal L negate positive D ⟨t,⟨mask,c,σ,new⟩⟩ := by
  unfold V19SampledWitness.sample
  apply congrArg (PMF.bind (Index.keys F n))
  funext key
  apply congrArg (PMF.bind (PMF.uniformOfFintype (SecondTape I f n i normal)))
  funext second
  apply congrArg (PMF.bind (PMF.uniformOfFintype (LaterTape I f n i)))
  funext later
  exact congrArg (fun law => law.bind (V19SampledWitness.sampleTerminal I f C R n i L negate positive))
    (terminal_memory_eq I f D R n i idle t mask c σ old new (keyTape I f n i normal key second later))

variable {Ω E : Type} [Fintype Ω] [Fintype E] {U : Type} (W : ℕ) [NeZero W]

include idle in
theorem experiment_memory_eq (plan : Plan Ω E (Bits (F.width n)) C.memory) :
    V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask c old σ =
      V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask c new σ := by
  unfold V19LookaheadWitness.experiment
  apply congrArg (PMF.bind _)
  funext z
  rw [sample_memory_eq I f D R n i normal L negate positive idle t mask c z.2 old new]

/-- Fix the root factory on public inputs. Its source argument is ignored,
and the actual native trial uses the same public mask and sender control. -/
def root (base : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) C.memory)
    (copy : Fin ((A I f).copies.count n)) (t : Transcript) (mask : Message) (c : C.Control) (_ : U) :
    Plan Ω E (Bits (F.width n)) C.memory :=
  {base copy t mask c with
    trial := fun _ => V19PrivateRootTrial.instrument I f C R n copy normal L negate positive t mask c}

include idle in
/-- Keeping the same physical input permits arbitrary replacements of the
classical source record. The complete stopped context and report agree. -/
theorem lookahead_memory_eq (base : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
      Plan Ω E (Bits (F.width n)) C.memory) (u v : U) :
    V19LookaheadWitness.experiment I f D R n i normal L negate positive W
      (root I f R n normal L negate positive base i t mask c u) t mask c old σ =
    V19LookaheadWitness.experiment I f D R n i normal L negate positive W
      (root I f R n normal L negate positive base i t mask c v) t mask c new σ := by
  exact experiment_memory_eq I f D R n i normal L negate positive idle t mask c σ old new W _

/-- Enter the oblivious root lookahead on the measured public mask and
the exact posterior returned by the native parent interval. -/
def afterMask (base : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) C.memory) :
    Option (Mask D) → PMF (Option ((StoppedOutcome Ω E (Bits (F.width n)) W × State C.memory) ×
      Option (V19SampledWitness.Report C (F.width n))))
  | none => PMF.pure none
  | some p => (V19LookaheadWitness.experiment I f D R n i normal L negate positive W
      (root I f R n normal L negate positive base i p.transcript p.packet p.control ())
      p.transcript p.packet p.control p.memory p.state).map some

include idle in
/-- From a fixed source-cut row, changing just its private log leaves the
entire native parent/measure-mask/lookahead continuation law unchanged. -/
theorem parent_lookahead_memory_eq (base : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
    Plan Ω E (Bits (F.width n)) C.memory)
    (tape : Tape (A I f) n) (j k : ℕ) (p : Option (Row D)) (memory : D.Memory) :
    ((V19OrderedSuffix.interval (A I f) n D R tape j p k).bind (atMask D (j+k))).bind
      (afterMask I f D R n i normal L negate positive W base) =
    ((V19OrderedSuffix.interval (A I f) n D R tape j (replaceRow D memory p) k).bind (atMask D (j+k))).bind
      (afterMask I f D R n i normal L negate positive W base) := by
  rw [← parentMask_replace D (A I f) n R tape j p memory k,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext q
  rcases q with _ | q
  · rfl
  · simp only [afterMask,replaceMask,Function.comp_apply,Option.map_some]
    exact congrArg (PMF.map some)
      (lookahead_memory_eq I f D R n i normal L negate positive idle q.transcript q.packet q.control
        q.state q.memory memory W base () ())

end Lookahead

section Physical

open V19NativeCoverage

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints
private abbrev Copies := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)

variable (ops : Copies I f n → Transcript → C.Control → SourceStopExecution.Recorder.Operations
    sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copies I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copies I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)

local notation "observer" => (fun i t m c (_ : Raw (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) => base i t m c)
local notation "ops₀" => (V19NativeCoverage.physicalOps I f C n ops)
local notation "init₀" => (V19NativeCoverage.rawInit I f n init (sites := sites))
local notation "base₀" => (V19NativeCoverage.rawBase I f C n observer (sites := sites))
local notation "recording" => (V19GuardedTransfer.recorder I f C n normal ops₀ init₀ base₀ some (W := W))

variable (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (component : Comp I f n) (i : Copies I f n)

/-- The actual selected continuation in the physical heavy-source count
has the same report law after replacing unrelated classical source memory.
The base root factory has no source-memory argument. -/
theorem finish_memory_eq (p : Option (Row (recording component))) (mem : (recording component).Memory) :
    V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate component i p =
      V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate component i
        (replaceRow (recording component) mem p) := by
  let D := recording component
  let R := V19Abort.rule I.wire f
  let jobs := V19ParentJobCoins.jobs I.wire f n normal i
  let source := V19FreshParent.sourceCut I.wire f n normal i
  let cut := V19PreKeyExecution.boundary (A I f) n i
  have idle := V19SourceAbort.emit_at_digest (F := F) (W := W) (A I f) n
    (V19OrderedRecorder.SourceClock.native I.wire f n normal) (componentActive (A I f) n component)
      ops₀ init₀ base₀ some i
  have sameMask (q : Option (Row D)) :
      V19RootCoverage.sendAtMask I f C n normal ops₀ init₀ base₀ component i q = atMask D cut q := by
    cases q <;> rfl
  have masks :
      (V19HeavyCutLaw.toMask I f C n normal ops init observer component i p).map (replaceMask D mem) =
      V19HeavyCutLaw.toMask I f C n normal ops init observer component i (replaceRow D mem p) := by
    unfold V19HeavyCutLaw.toMask
    rw [funext sameMask]
    exact jobsMask_replace D R n jobs source cut p mem
  unfold V19HeavyCutLaw.finish
  rw [← masks,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext q
  rcases q with _ | q
  · rfl
  · let plan := base i q.transcript q.packet q.control
    exact congrArg (PMF.map Prod.snd)
      (experiment_memory_eq I f D R n i normal L negate positive idle q.transcript q.packet q.control
        q.state q.memory mem W plan)

end Physical

end
end OwfCommit.V19HeavyOblivious
