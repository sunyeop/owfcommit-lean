import V19OrderedMissing
import V19ResampledTrial
import V19GuardedTransfer
import V19PrivateRootTrial

/-! Split the physical guarded capture at the measured mask. The prefix law
uses only the past tape, and the root operation keeps the emitted mask. -/
namespace OwfCommit.V19RootCoverage

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open V19PrivateStopping V19PublicKey V19KeyInjection V19FutureTape V19RecordedRun
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)

private abbrev A := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev clock := V19OrderedRecorder.SourceClock.native I.wire f n normal
private abbrev cut (i : Fin ((A I f).copies.count n)) := V19PreKeyExecution.boundary (A I f) n i

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Source := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
private abbrev Word := Bits (F.width n)

variable (ops : Fin ((A I f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((A I f).copies.count n) → Source (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
  (root : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
    Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)
  (c : Fin (J I f n))

private abbrev active := componentActive (A I f) n c
private abbrev D := V19GuardedTransfer.recorder I f C n normal ops initial root some (W := W) c
private abbrev choose : Predicate (D I f C n normal ops initial root c (W := W)) (A I f) n :=
  fun i t y m => V19ScheduledRecorder.choose I f n i t y m.lists
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Mask := V19PostMaskCut.Masked C (V19OrderedRecorder.Memory F (A I f) n W
  (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints)))

local notation "D₀" => (D I f C n normal ops initial root c (W := W))
local notation "M₀" => (Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))

variable (i : Copy I f n)

/-- The sender emits its mask on the pending physical row before the root
instrument acts. A prior abort is absorbing. -/
def sendAtMask : Option (Row D₀) → PMF (Option M₀)
  | none => PMF.pure none
  | some p => V19PostMaskCut.sendMask (cut I f n i) p.transcript (p.control,p.state) p.memory

/-- Attach the original-weight stopped root measurement to the immutable
mask and its preceding transcript. -/
def captureRoot : Option M₀ → PMF (Option (V19OrderedArrival.Saved D₀))
  | none => PMF.pure none
  | some m => (V19OrderedRecorder.rootOperation (F := F) (W := W) (A I f) n root some i m).map
      fun out => some ⟨m.transcript,⟨m.packet,m.control,out.2.2,out.1⟩⟩

/-- At the actual native mask clock, source capture has already finished.
The exact guarded emitter is raw mask send followed by stopped root. -/
theorem emission_eq_preRoot (enabled : active I f n c i = true) (p : Option (Row D₀)) :
    V19OrderedArrival.emission D₀ (cut I f n i) p =
      (sendAtMask I f C n normal ops initial root c i (W := W) p).bind
        (captureRoot I f C n normal ops initial root c i (W := W)) := by
  cases p with
  | none => simp [V19OrderedArrival.emission,sendAtMask,captureRoot]
  | some p =>
    rw [V19OrderedArrival.emission, V19SourceAbort.emit_at_mask (F := F) (W := W) (A I f) n
      (clock I f n normal) (active I f n c) ops initial root some i enabled
      (V19SourceAbort.native_source_off_at_mask I.wire f n normal (active I f n c) i) p,
      PMF.map_bind]
    let sent := V19PostMaskCut.sendMask (cut I f n i) p.transcript (p.control,p.state) p.memory
    change sent.bind _ = sent.bind (captureRoot I f C n normal ops initial root c i (W := W))
    dsimp only [sent,V19PostMaskCut.sendMask]
    rw [PMF.bind_map, PMF.bind_map]
    apply congrArg (PMF.bind ((C.send (cut I f n i) p.transcript p.control).run p.state))
    funext out
    rcases out with _ | ⟨packet,control,post⟩ <;>
      simp [captureRoot,PMF.map_comp,Function.comp_def,PMF.pure_map]

private abbrev pending (past : V19ResampledTrial.PastTape I f n i normal) :=
  let tape := join (A I f) n i (firstWidth_le I.wire f n normal i) true past
    (blankFuture (A I f) n i (V19ResampledTrial.width I f n i normal))
  (pruned D₀ (A I f) n (rule I f) (choose I f C n normal ops initial root c) tape (active I f n c)).run
    (cut I f n i)

/-- Physical pre-root distribution. This retains the unfiltered mask
posterior and source memory, and samples only past receiver tape. -/
def preRootLaw : PMF (Option M₀) :=
  (PMF.uniformOfFintype (V19ResampledTrial.PastTape I f n i normal)).bind fun past =>
    (pending I f C n normal ops initial root c i (W := W) past).bind
      (sendAtMask I f C n normal ops initial root c i (W := W))

theorem capture_eq_preRoot (enabled : active I f n c i = true) :
    V19ResampledTrial.capture I f D₀ (rule I f) n i normal
      (choose I f C n normal ops initial root c) (active I f n c) =
    (preRootLaw I f C n normal ops initial root c i (W := W)).bind
      (captureRoot I f C n normal ops initial root c i (W := W)) := by
  unfold V19ResampledTrial.capture preRootLaw V19FutureTape.savedMask
  simp only [PMF.bind_bind]
  congr 1
  funext past
  congr 1
  funext p
  exact emission_eq_preRoot I f C n normal ops initial root c i enabled p

theorem preRoot_finite : (preRootLaw I f C n normal ops initial root c i (W := W)).support.Finite := by
  unfold preRootLaw
  rw [PMF.support_bind]
  apply (Set.toFinite _).biUnion
  intro past _
  rw [PMF.support_bind]
  apply (V19PendingPrefix.finite D₀ (A I f) n (rule I f) (choose I f C n normal ops initial root c)
    (active I f n c) _ (cut I f n i)).biUnion
  rintro (_ | p) _
  · rw [sendAtMask,PMF.support_pure]
    exact Set.finite_singleton _
  · simp only [sendAtMask,V19PostMaskCut.sendMask,Action.run,PMF.map_comp,PMF.support_map]
    exact (Set.toFinite _).image _

def preRootIndex :
    letI := (preRoot_finite I f C n normal ops initial root c i (W := W)).fintype
    Fin (Fintype.card (preRootLaw I f C n normal ops initial root c i (W := W)).support) ≃
      (preRootLaw I f C n normal ops initial root c i (W := W)).support :=
  letI := (preRoot_finite I f C n normal ops initial root c i (W := W)).fintype
  (Fintype.equivFin _).symm

section Trial

open V19RecorderInstrument SourceRootReadout SourceStopExecution RecorderFirstOccurrence

private def fresh (listed : Slots F n W) (w : Word (F := F) n) : Bool :=
  decide (w ∉ V19RecordedSecond.savedWords n listed)

omit [NeZero W] in
private theorem fresh_flag (listed : Slots F n W) (a : Option (Word (F := F) n)) :
    (a.filter (fresh n listed)).isSome = decide (V19OrderedMissing.absent W some listed a) := by
  cases a with
  | none => simp [V19OrderedMissing.absent]
  | some w =>
    have absent : V19OrderedMissing.absent W some listed (some w) ↔
        w ∉ V19RecordedSecond.savedWords n listed := by
      simp only [V19OrderedMissing.absent,Option.bind_some,Option.some.injEq,exists_eq_left',
        V19OrderedFresh.mem_slots]
      push Not
      rfl
    by_cases h : w ∉ V19RecordedSecond.savedWords n listed <;> simp [fresh,Option.filter,h,absent]

variable (native : Transcript → Message → C.Control → Instrument (Option (Word (F := F) n)) C.memory)

/-- A fresh output uses the original stopped posterior and excludes saved
words by a classical filter on the new report. -/
def readTrial : Option (V19OrderedArrival.Saved D₀) → PMF (Option (Word (F := F) n))
  | none => PMF.pure none
  | some m => (Quantum.law (native m.transcript m.emission.digest m.emission.control) m.emission.state).map
      (Option.filter (fresh n (m.emission.memory.lists i)))

/-- The untouched root plan supplies the full stopped-run law, including
the history, estimate and retained state of each stop. -/
abbrev stoppedRoot (m : M₀) :=
  measured ((root i m.transcript m.packet m.control (m.memory.sources i)).liveStopped W) m.state

/-- Attach a new trial to the stopped root, with its raw word law recorded
before freshness is tested. Agreement is required only on actual stopped
posteriors and only for the observed outcome. -/
theorem captureRoot_replay_onSupport (m : M₀)
    (uses : ∀ z ∈ (stoppedRoot I f C n root i m).support,
      Quantum.law ((root i m.transcript m.packet m.control (m.memory.sources i)).trial z.1.1) z.2 =
      Quantum.law (native m.transcript m.packet m.control) z.2) :
    (((captureRoot I f C n normal ops initial root c i (W := W) (some m)).bind
      (readTrial I f C n normal ops initial root c i native (W := W))).map Option.isSome) =
      V19OrderedMissing.rootMissing W (A I f) n root some i m := by
  let μ := stoppedRoot I f C n root i m
  let out : StoppedOutcome Ω E (Word (F := F) n) W × State C.memory → V19OrderedArrival.Saved D₀ :=
    fun z => ⟨m.transcript,⟨m.packet,m.control,z.2,
      {m.memory with lists := Function.update m.memory.lists i (priorSlots some z.1)}⟩⟩
  have rootLaw : captureRoot I f C n normal ops initial root c i (W := W) (some m) =
      μ.map (some ∘ out) := by
    rw [captureRoot,V19OrderedRecorder.rootOperation,V19PostMaskCut.instrumentOperation,PMF.map_comp]
    rfl
  rw [rootLaw, PMF.bind_map, PMF.map_bind, V19OrderedMissing.rootMissing,
    V19OrderedMissing.rootWithFresh, V19OrderedMissing.stoppedWithFresh, PMF.map_comp,PMF.map_bind]
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext z live
  rw [uses z live]
  simp only [readTrial,Function.comp_apply,PMF.map_comp]
  congr 1
  funext a
  exact fresh_flag n _ a

/-- Pointwise agreement for every input state suffices for the fresh draw. -/
theorem captureRoot_replay (m : M₀)
    (uses : ∀ ω (ρ : State C.memory),
      Quantum.law ((root i m.transcript m.packet m.control (m.memory.sources i)).trial ω) ρ =
      Quantum.law (native m.transcript m.packet m.control) ρ) :
    (((captureRoot I f C n normal ops initial root c i (W := W) (some m)).bind
      (readTrial I f C n normal ops initial root c i native (W := W))).map Option.isSome) =
      V19OrderedMissing.rootMissing W (A I f) n root some i m :=
  captureRoot_replay_onSupport I f C n normal ops initial root c i native m
    (fun z _ => uses z.1.1 z.2)

/-- The first-occurrence expression on the physical state just before root
capture. Give the prior-abort outcome its original weight and score zero. -/
def virtualAt : Option M₀ → ℝ
  | none => 0
  | some m =>
    let plan := root i m.transcript m.packet m.control (m.memory.sources i)
    RecordingCoverage.uniformStopMass
      (fun z : Σ _ : Ω, History E (Word (F := F) n) W =>
        ((plan.virtual W).branch z (unitReference m.state.density)).trace.re)
      (fun z j => RecordingCoverage.Fresh (historyTrial W z.2) j)

/-- Average the virtual cost with the original physical weights of the
pre-root rows, including failure to reach or emit a mask. -/
def virtualAverage : ℝ :=
  V19MarkedMass.mean (preRootLaw I f C n normal ops initial root c i (W := W))
    (preRootIndex I f C n normal ops initial root c i) (virtualAt I f C n root i)

private theorem success_mean {X B : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (read : X → PMF (Option B)) :
    (V19ForcedCertificate.success (μ.bind read)).toReal =
      V19MarkedMass.mean μ e (fun x => (V19ForcedCertificate.success (read x)).toReal) := by
  unfold V19ForcedCertificate.success V19MarkedMass.mean
  rw [PMF.map_bind,ProverResponseLaw.Sectors.bind_support μ e,ENNReal.toReal_sum]
  · simp only [ProverResponseLaw.prefixWeight,ENNReal.toReal_mul]
  · intro j _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- From the actual post-mask continuation law, bound success by the
virtual first-occurrence experiment on each original pre-root input. -/
theorem success_le_virtual_onSupport (enabled : active I f n c i = true) (read : PMF (Option (Word (F := F) n)))
    (factor : read = (V19ResampledTrial.capture I f D₀ (rule I f) n i normal
      (choose I f C n normal ops initial root c) (active I f n c)).bind
      (readTrial I f C n normal ops initial root c i native (W := W)))
    (uses : ∀ (m : M₀), some m ∈ (preRootLaw I f C n normal ops initial root c i (W := W)).support →
      ∀ z ∈ (stoppedRoot I f C n root i m).support,
        Quantum.law ((root i m.transcript m.packet m.control (m.memory.sources i)).trial z.1.1) z.2 =
        Quantum.law (native m.transcript m.packet m.control) z.2) :
    (V19ForcedCertificate.success read).toReal ≤ virtualAverage I f C n normal ops initial root c i (W := W) := by
  rw [factor,capture_eq_preRoot I f C n normal ops initial root c i enabled,PMF.bind_bind,
    success_mean _ (preRootIndex I f C n normal ops initial root c i),virtualAverage]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have live := ((preRootIndex I f C n normal ops initial root c i (W := W)) j).property
  generalize ((preRootIndex I f C n normal ops initial root c i (W := W)) j).val = mask at live ⊢
  cases mask with
  | none => simp [captureRoot,readTrial,virtualAt,V19ForcedCertificate.success,PMF.pure_bind,PMF.pure_map]
  | some m =>
    unfold V19ForcedCertificate.success
    dsimp only
    rw [captureRoot_replay_onSupport I f C n normal ops initial root c i native m (uses m live)]
    exact V19OrderedMissing.rootMissing_virtual W (A I f) n root some i m

/-- Agreement of the report law on all input states bounds the fresh draw.
The earlier stopped and virtual cycles use the original plan. -/
theorem success_le_virtual (enabled : active I f n c i = true) (read : PMF (Option (Word (F := F) n)))
    (factor : read = (V19ResampledTrial.capture I f D₀ (rule I f) n i normal
      (choose I f C n normal ops initial root c) (active I f n c)).bind
      (readTrial I f C n normal ops initial root c i native (W := W)))
    (uses : ∀ (m : M₀) ω (ρ : State C.memory),
      Quantum.law ((root i m.transcript m.packet m.control (m.memory.sources i)).trial ω) ρ =
      Quantum.law (native m.transcript m.packet m.control) ρ) :
    (V19ForcedCertificate.success read).toReal ≤ virtualAverage I f C n normal ops initial root c i (W := W) :=
  success_le_virtual_onSupport I f C n normal ops initial root c i native enabled read factor
    (fun m _ z _ => uses m z.1.1 z.2)

end Trial

section NativeTrial

open SourceStopExecution

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- Equip the raw guarded root plan with the actual native suffix trial.
The root and the estimate, reverse and repair fields are supplied by the
caller; the trial has the concrete word instrument at this mask. -/
def withNativeTrial (copy : Copy I f n) (t : Transcript) (mask : Message) (control : C.Control)
    (source : Source (T := T) (sites := sites) (padded := padded) (estimates := estimates)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) : Plan Ω E (Word (F := F) n) C.memory :=
  { root copy t mask control source with
      trial := fun _ => V19PrivateRootTrial.instrument I f C (rule I f) n copy normal L negate positive t mask control }

/-- The native forced continuation can be scored with the original root
plan when the fresh outcome agrees on every reached stopped posterior. -/
theorem forcedSuccess_le_of_supported_law (j : Fin (s I f n))
    (uses : let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
      ∀ (m : M₀), some m ∈ (preRootLaw I f C n normal ops initial root c copy (W := W)).support →
        ∀ z ∈ (stoppedRoot I f C n root copy m).support,
          Quantum.law ((root copy m.transcript m.packet m.control (m.memory.sources copy)).trial z.1.1) z.2 =
          Quantum.law (V19PrivateRootTrial.instrument I f C (rule I f) n copy normal L negate positive
            m.transcript m.packet m.control) z.2) :
    let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.forcedSuccess I f C n normal ops initial root some negate L positive (W := W) c j ≤
      virtualAverage I f C n normal ops initial root c copy (W := W) := by
  dsimp only
  let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
  let D₁ := D I f C n normal ops initial root c (W := W)
  let ch := choose I f C n normal ops initial root c (W := W)
  let native := V19PrivateRootTrial.instrument I f C (rule I f) n copy normal L negate positive
  have enabled : active I f n c copy = true := V19PendingSelection.copy_active I f n c j
  have idle := V19SourceAbort.emit_at_digest (F := F) (W := W) (A I f) n (clock I f n normal)
    (active I f n c) ops initial root some copy
  apply success_le_virtual_onSupport I f C n normal ops initial root c copy native enabled
  · refine (V19PrivateRootTrial.experiment_eq I f (rule I f) n copy normal L negate positive D₁
      V19OrderedRecorder.Memory.lists idle ch (active I f n c)).trans ?_
    congr 1
    funext row
    cases row <;> rfl
  · exact uses

/-- Agreement of outcome laws on all input states is enough. The bound
uses the original root plan and the histories it actually produces. -/
theorem forcedSuccess_le_of_law (j : Fin (s I f n))
    (uses : let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
      ∀ t mask control source ω (ρ : State C.memory),
        Quantum.law ((root copy t mask control source).trial ω) ρ =
        Quantum.law (V19PrivateRootTrial.instrument I f C (rule I f) n copy normal L negate positive
          t mask control) ρ) :
    let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.forcedSuccess I f C n normal ops initial root some negate L positive (W := W) c j ≤
      virtualAverage I f C n normal ops initial root c copy (W := W) :=
  forcedSuccess_le_of_supported_law I f C n normal ops initial root c L negate positive j
    (fun m _ z _ => uses m.transcript m.packet m.control (m.memory.sources _) z.1.1 z.2)

/-- Specialize the law comparison to the plan with the native physical
trial installed at each copy. -/
theorem forcedSuccess_le (j : Fin (s I f n)) :
    let concreteRoot := withNativeTrial I f C n normal root L negate positive
    let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.forcedSuccess I f C n normal ops initial concreteRoot some negate L positive (W := W) c j ≤
      virtualAverage I f C n normal ops initial concreteRoot c copy (W := W) :=
  forcedSuccess_le_of_law I f C n normal ops initial (withNativeTrial I f C n normal root L negate positive)
    c L negate positive j (by intros; rfl)

end NativeTrial

end
end OwfCommit.V19RootCoverage
