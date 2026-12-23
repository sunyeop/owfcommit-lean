import V19HeavyParentInstrument
import V19HeavyValidOpenings
import V19HeavyBasisLaw
import V19HeavyReadout

/-! Finite coherent preparation of all the source openings in the v19
continuation. The source's classical stop and saved log are absent from the
circuit inputs. They may still be correlated with its input state. -/
namespace OwfCommit.V19HeavyPreparation

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open V19PrivateStopping V19NativeCoverage SourceStopExecution V19HeavyParentInstrument
open V19RecorderInstrument V19SourceInstrument
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
open private OwfCommit.V19SourceMiss.lookahead from V19SourceMiss

private def afterStop {Y X : Type} [Fintype Y] [Fintype X] {k : ℕ}
    (stop : Instrument Y k) (last : Instrument X k) : Instrument X k :=
  RecorderMarginals.readout (keepThen stop (fun _ => last)) Prod.snd

private theorem afterStop_law {Y X : Type} [Fintype Y] [Fintype X] {k : ℕ}
    (stop : Instrument Y k) (last : Instrument X k) (ρ : State k) :
    Quantum.law (afterStop stop last) ρ = (measured stop ρ).bind fun z => Quantum.law last z.2 := by
  rw [afterStop,V19HeavyWitnessInstrument.law_readout,← measured_labels (keepThen stop _),PMF.map_comp,
    measured_keepThen,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  rw [PMF.map_comp]
  exact measured_labels last z.2

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]
local notation "R₀" => V19Abort.rule I.wire f
local notation "Opened" => V19HeavyFreshTrial.Opened I f n

private def atMask (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) :
    Instrument Opened C.memory :=
  afterStop ((factory i t mask ctrl).liveStopped W)
    (V19HeavyFreshTrial.fresh I f C R₀ n i normal L negate positive blank t mask ctrl)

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
private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints
variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))

local notation "observer" => (fun i t m c (_ : Raw (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) => factory i t m c)
local notation "D₀" => (OwfCommit.V19HeavyCutLaw.recording I f C n normal ops init observer (W := W))
local notation "encode₀" => (V19HeavyFreshTrial.encode I f n)

/-- One physical preparation on the supplied state produces exactly the
joint openings of the guarded continuation, including the failure outcome. -/
theorem instrument_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c)) :
    Quantum.law (instrument I f C n normal factory positive L negate blank W i p.transcript p.control) p.state =
      (V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (encode₀ i normal) := by
  unfold instrument program
  rw [V19HeavyWitnessInstrument.law_readout,terminal_eq I f C n normal ops init observer c i none
    (atMask I f C n normal factory positive L negate blank W i) p]
  unfold V19HeavyCutLaw.finish
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext m
  cases m with
  | none => simp [V19HeavyCutLaw.reports,PMF.pure_map,V19HeavyFreshTrial.encode]
  | some m =>
    dsimp only [Option.elim_some]
    rw [atMask,afterStop_law]
    simp only [V19HeavyCutLaw.reports,OwfCommit.V19SourceMiss.lookahead,V19LookaheadWitness.experiment,
      PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext z
    have idle := V19SourceAbort.emit_at_digest (F := F) (W := W) (A I f) n
      (V19OrderedRecorder.SourceClock.native I.wire f n normal) (componentActive (A I f) n c)
      (physicalOps I f C n ops) (rawInit I f n init (sites := sites))
      (rawBase I f C n observer (sites := sites)) some i
    exact V19HeavyFreshTrial.fresh_law I f R₀ n i normal L negate positive (D₀ c) blank
      ⟨m.transcript,⟨m.packet,m.control,z.2,m.memory⟩⟩ idle

/-- A basis read after the actual forward unitary on a fresh workspace has
the full joint law. The outer option distinguishes the blank workspace from
an encoded abort. -/
theorem forward_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c)) :
    let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    (Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
      (V19HeavyBasisLaw.initialized J p.state))).map (V19TrialDilation.readLabel J) =
      ((V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (encode₀ i normal)).map some := by
  dsimp only
  rw [V19HeavyBasisLaw.measure_forward,instrument_law]

/-- A selected source reads its own index and image from the same joint
opening, with the seed and fingerprint still to be sampled. -/
theorem observation_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c))
    (site : Fin (V19ProtectedMiss.sitesAt I f n)) :
    let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    (Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
      (V19HeavyBasisLaw.initialized J p.state))).map (fun j =>
        V19HeavyFreshTrial.observation I f n ((V19TrialDilation.readLabel J j).join) site) =
      (V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (fun r => V19HeavyReportCount.observation I f n i normal r site) := by
  let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
  let read (x : Option Opened) := V19HeavyFreshTrial.observation I f n x.join site
  change (PMF.map (read ∘ V19TrialDilation.readLabel J) _) = _
  rw [← PMF.map_comp,forward_law I f C n normal factory positive L negate blank W ops init c i p,
    PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext r
  exact V19HeavyFreshTrial.observation_encode I f n i normal r site

/-- The physical basis interpretation uses a single acceptance flag for
all slots. On every reached source cut this yields the same site marginal
as the report, including rejected trials. -/
theorem accepted_observation_law (c : Comp I f n) (i : Copy I f n) (p : Row (D₀ c))
    (live : some p ∈ (V19HeavyCutLaw.sourceLaw I f C n normal ops init observer c i (W := W)).support)
    (site : Fin (V19ProtectedMiss.sitesAt I f n)) :
    let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    (Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
      (V19HeavyBasisLaw.initialized J p.state))).map (fun j =>
        if V19HeavyValidOpenings.basisAccepted I f n J id j then
          some (V19HeavyValidOpenings.basisIndex I f n J id site j,
            V19HeavyValidOpenings.basisImage I f n J id site j)
        else none) =
      (V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)).map
        (fun r => V19HeavyReportCount.observation I f n i normal r site) := by
  let J := instrument I f C n normal factory positive L negate blank W i p.transcript p.control
  let read (x : Option Opened) := V19HeavyValidOpenings.projected I f n (x.bind id) site
  let μ := V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (some p)
  change (PMF.map (read ∘ V19TrialDilation.readLabel J) _) = _
  rw [← PMF.map_comp,forward_law I f C n normal factory positive L negate blank W ops init c i p,
    PMF.map_comp,PMF.map_comp]
  change μ.map _ = μ.map _
  unfold PMF.map
  rw [← PMF.bindOnSupport_eq_bind μ,← PMF.bindOnSupport_eq_bind μ]
  apply congrArg (PMF.bindOnSupport μ)
  funext r seen
  apply congrArg PMF.pure
  change V19HeavyValidOpenings.projected I f n (encode₀ i normal r) site =
    V19HeavyReportCount.observation I f n i normal r site
  cases r with
  | none => rfl
  | some q =>
    obtain ⟨valid,t,mask,key,_,clock,ext⟩ :=
      V19HeavyCutLaw.finish_report I f C n normal ops init observer positive L negate c i live seen
    exact (V19HeavyValidOpenings.projected_encode I f n R₀ i normal positive (some q)
      (mask := mask) clock (by rintro _ ⟨⟩; exact valid) (by rintro _ ⟨⟩; exact ⟨key,ext⟩)
      site).trans (V19HeavyFreshTrial.observation_encode I f n i normal _ site)

end
end OwfCommit.V19HeavyPreparation

