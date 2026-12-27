import OwfCommit.Recording.HeavySources.ParentInstrument
import OwfCommit.Recording.HeavySources.ValidOpenings
import OwfCommit.Recording.HeavySources.BasisLaw
import OwfCommit.Recording.HeavySources.Readout

/-!
Prepare all source openings coherently for the continuation. The classical stopping time
and saved log may be correlated with the input state, but the circuit receives neither
as input.
-/
namespace OwfCommit.HeavyPreparation

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey
open PrivateStopping NativeCoverage SourceStopExecution HeavyParentInstrument
open PreKeyInstrument SourceInstrument
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HeavyCutLaw.recording from OwfCommit.Recording.HeavySources.CutLaw
open private OwfCommit.SourceMiss.lookahead from OwfCommit.Recording.Coverage.SourceMiss

private def afterStop {Y X : Type} [Fintype Y] [Fintype X] {k : ℕ}
    (stop : Instrument Y k) (last : Instrument X k) : Instrument X k :=
  RecorderMarginals.readout (keepThen stop (fun _ => last)) Prod.snd

private theorem afterStop_law {Y X : Type} [Fintype Y] [Fintype X] {k : ℕ}
    (stop : Instrument Y k) (last : Instrument X k) (ρ : State k) :
    Quantum.law (afterStop stop last) ρ = (measured stop ρ).bind fun z => Quantum.law last z.2 := by
  rw [afterStop,HeavyWitnessInstrument.law_readout,← measured_labels (keepThen stop _),PMF.map_comp,
    measured_keepThen,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  rw [PMF.map_comp]
  exact measured_labels last z.2

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "Opened" => HeavyFreshTrial.Opened I f n

private def atMask (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) :
    Instrument Opened C.memory :=
  afterStop ((factory i t mask ctrl).liveStopped W)
    (HeavyFreshTrial.fresh I f C R₀ n i normal L negate positive blank t mask ctrl)

/-- Compile parents, the actual mask, the stopped root cycles, and the
fresh reflected trial with its full tuple of source openings. -/
def program (i : Copy I f n) (t : Transcript) (ctrl : C.Control) : Program Opened C.memory :=
  withTerminal none (atMask I f C n normal factory positive L negate blank W i)
    (atCopy I f C n normal i (some (t,ctrl)))

/-- The finite Kraus instrument retains private path labels in its dilation. -/
def instrument (i : Copy I f n) (t : Transcript) (ctrl : C.Control) : Instrument Opened C.memory :=
  let P := program I f C n normal factory positive L negate blank W i t ctrl
  RecorderMarginals.readout P.instrument P.report

variable {T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
private abbrev Raw := RawSource.Raw T padded estimates seeds indices fingerprints
variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))

local notation "observer" => (fun i t m c (_ : Raw (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) => factory i t m c)
local notation "D₀" => (OwfCommit.HeavyCutLaw.recording I f C n normal ops init observer (W := W))
local notation "encode₀" => (HeavyFreshTrial.encode I f n)

/-- One physical preparation on the supplied state produces exactly the
joint openings of the guarded continuation, including the failure outcome. -/
theorem instrument_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c)) :
    Quantum.law (instrument I f C n normal factory positive L negate blank W i p.transcript p.control) p.state =
      (HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (encode₀ i normal) := by
  unfold instrument program
  rw [HeavyWitnessInstrument.law_readout,terminal_eq I f C n normal ops init observer c i none
    (atMask I f C n normal factory positive L negate blank W i) p]
  unfold HeavyCutLaw.finish
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext m
  cases m with
  | none => simp [HeavyCutLaw.reports,PMF.pure_map,HeavyFreshTrial.encode]
  | some m =>
    dsimp only [Option.elim_some]
    rw [atMask,afterStop_law]
    simp only [HeavyCutLaw.reports,OwfCommit.SourceMiss.lookahead,LookaheadWitness.experiment,
      PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext z
    have idle := SourceAbort.emit_at_digest (F := F) (W := W) (A I f) n
      (OrderedRecorder.SourceClock.native I.wire f n normal) (componentActive (A I f) n c)
      (physicalOps I f C n ops) (rawInit I f n init (sites := sites))
      (rawBase I f C n observer (sites := sites)) some i
    exact HeavyFreshTrial.fresh_law I f R₀ n i normal L negate positive (D₀ c) blank
      ⟨m.transcript,⟨m.packet,m.control,z.2,m.memory⟩⟩ idle

/-- A basis read after the actual forward unitary on a fresh workspace has
the full joint law. The outer option distinguishes the blank workspace from
an encoded abort. -/
theorem forward_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c)) :
    let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    (Quantum.basis (Quantum.rotate (TrialDilation.forward J)
      (HeavyBasisLaw.initialized J p.state))).map (TrialDilation.readLabel J) =
      ((HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (encode₀ i normal)).map some := by
  dsimp only
  rw [HeavyBasisLaw.measure_forward,instrument_law]

/-- A selected source reads its own index and image from the same joint
opening, with the seed and fingerprint still to be sampled. -/
theorem observation_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c))
    (site : Fin (ProtectedMiss.sitesAt I f n)) :
    let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    (Quantum.basis (Quantum.rotate (TrialDilation.forward J)
      (HeavyBasisLaw.initialized J p.state))).map (fun j =>
        HeavyFreshTrial.observation I f n ((TrialDilation.readLabel J j).join) site) =
      (HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (fun r => HeavyReportCount.observation I f n i normal r site) := by
  let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
  let read (x : Option Opened) := HeavyFreshTrial.observation I f n x.join site
  change (PMF.map (read ∘ TrialDilation.readLabel J) _) = _
  rw [← PMF.map_comp,forward_law I f C n normal factory positive L negate blank W ops init c i p,
    PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext r
  exact HeavyFreshTrial.observation_encode I f n i normal r site

/-- The physical basis interpretation uses a single acceptance flag for
all slots. On every reached source cut this yields the same site marginal
as the report, including rejected trials. -/
theorem accepted_observation_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c))
    (live : some p ∈ (HeavyCutLaw.sourceLaw I f C n normal ops init observer c i (W := W)).support)
    (site : Fin (ProtectedMiss.sitesAt I f n)) :
    let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    (Quantum.basis (Quantum.rotate (TrialDilation.forward J)
      (HeavyBasisLaw.initialized J p.state))).map (fun j =>
        if HeavyValidOpenings.basisAccepted I f n J id j then
          some (HeavyValidOpenings.basisIndex I f n J id site j,
            HeavyValidOpenings.basisImage I f n J id site j)
        else none) =
      (HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (fun r => HeavyReportCount.observation I f n i normal r site) := by
  let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
  let read (x : Option Opened) := HeavyValidOpenings.projected I f n (x.bind id) site
  let μ := HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)
  change (PMF.map (read ∘ TrialDilation.readLabel J) _) = _
  rw [← PMF.map_comp,forward_law I f C n normal factory positive L negate blank W ops init c i p,
    PMF.map_comp,PMF.map_comp]
  change μ.map _ = μ.map _
  unfold PMF.map
  rw [← PMF.bindOnSupport_eq_bind μ,← PMF.bindOnSupport_eq_bind μ]
  apply congrArg (PMF.bindOnSupport μ)
  funext r seen
  apply congrArg PMF.pure
  change HeavyValidOpenings.projected I f n (encode₀ i normal r) site =
    HeavyReportCount.observation I f n i normal r site
  cases r with
  | none => rfl
  | some q =>
    obtain ⟨valid,t,mask,key,_,clock,ext⟩ :=
      HeavyCutLaw.finish_report I f C n normal ops init observer positive L negate c i live seen
    exact (HeavyValidOpenings.projected_encode I f n R₀ i normal positive (some q)
      (mask := mask) clock (by rintro _ ⟨⟩; exact valid) (by rintro _ ⟨⟩; exact ⟨key,ext⟩)
      site).trans (HeavyFreshTrial.observation_encode I f n i normal _ site)

end
end OwfCommit.HeavyPreparation
