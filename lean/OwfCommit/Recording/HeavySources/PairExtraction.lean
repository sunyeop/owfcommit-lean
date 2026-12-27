import OwfCommit.Recording.HeavySources.SourceCost
import OwfCommit.Recording.HeavySources.SourceInversion
import OwfCommit.Extraction.NativeIHMixedReplay

/-! Join the measured source pair with the actual pre-IH sender and the
CHV terminal guarantee. All aborts keep their original weights. -/
namespace OwfCommit.HeavyPairExtraction

open NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey
open PrivateStopping TreeSourceExtraction NativeIHSource NativeIHLocalReplay
open NativeIHRecordedReplay SourceStopExecution SourceStopExecution.Recorder
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.NativeIHRecordedReplay.scoredAt_choices from OwfCommit.Extraction.NativeIHRecordedReplay

section Choices

variable {Θ State Image : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
  (P : Program Θ State u m k T sites padded d estimates seeds indices fingerprints)

private theorem scored_through_checkpoints (context : PMF Θ) :
    (P.joint context).map P.score = (sampleChoice T sites padded).bind fun
      | none => PMF.pure false
      | some c => ((checkpoints (P := P) context c).bind fun
          | none => PMF.pure Records.abort
          | some row => recordedAt (row.2.2.operationsAt c.site P.index row.2.1) row.2.2.start c).map
            Records.score := by
  rw [Program.joint, PMF.map_bind]
  simp_rw [OwfCommit.NativeIHRecordedReplay.scoredAt_choices P]
  rw [PMF.bind_comm context (sampleChoice T sites padded)]
  congr 1
  funext choice
  cases choice with
  | none => exact PMF.bind_const _ _
  | some c =>
    dsimp only
    rw [PMF.map_bind]
    have eq := congrArg (PMF.map Records.score) (readout_checkpoints (P := P) context c)
    simp only [PMF.map_bind, PMF.map_comp, liveReadout_score] at eq
    exact eq

omit [Nonempty (Fin padded)] in
private theorem kernel_run_of_steps {M O : Type} {K L : Kernel M O padded}
    (draw : K.draw = L.draw) (advance : K.advance = L.advance)
    (len : ℕ) (s : M) (tape : Fin len → Fin padded) :
    K.run s len tape = L.run s len tape := by
  induction len generalizing s with
  | zero => rfl
  | succ len ih => simp only [Kernel.run,draw,advance,ih]

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
private theorem recordedAt_of_steps
    (S R : Operations sites padded d estimates seeds indices fingerprints (Bits u))
    (start : Memory d) (c : Choice T sites padded)
    (draw : S.kernel.draw = R.kernel.draw) (advance : S.kernel.advance = R.kernel.advance)
    (flags : S.positiveObserved c.source = R.positiveObserved c.source) :
    recordedAt S start c = recordedAt R start c := by
  rw [recordedAt_run, recordedAt_run, kernel_run_of_steps draw advance]
  apply congrArg (fun read => (R.kernel.run start T c.schedule).map read)
  funext out
  simp only [record,flags]

end Choices

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Component := Fin ((A I f).componentsPred n+1)
private abbrev Copy := Fin ((A I f).copies.count n)
variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices range : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]
private abbrev Raw := RawSource.Raw T padded estimates seeds indices range

variable (ops : Copy I f n → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices range (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (range := range))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (range := range) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Component I f n) (copy : Copy I f n)

local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f C n normal ops init base component (W := W))
local notation "before₀" => (HeavyCapturedCut.before I f C n normal ops init base component copy (W := W))
local notation "pair₀" => (HeavySourceCost.pairLaw I f C n normal ops init base component copy (W := W))

/-- Use the table from the observed protected transcript of this very
sender row when scoring the two physical source stops. -/
def protectedOps (p : Row D₀) : Operations sites padded C.memory estimates seeds indices range (Bits (d n)) :=
  {ops copy p.transcript p.control with
    heavy := MaskCandidates.heavyTable I.wire f n normal copy (heavySlack n) p.transcript}

local notation "protected₀" => (protectedOps I f C n normal ops init base component copy (W := W))

variable {contexts : ℕ} {PrefixState : Type}
  (P : Program (Fin contexts) PrefixState (d n) (pivots n (d n)) (ThresholdParameters.output n 0)
    T sites padded C.memory estimates seeds indices range)
  (context : PMF (Fin contexts))

/-- The operational comparison takes place after completing the selected
native source, before either opening or the CHV target is read. The
protected transcript and state identify the operations, not the scores. -/
structure Replay where
  read : Prepared P → Row D₀
  checkpoint : ∀ c, ((checkpoints (P := P) context c).map (Option.map read)) = before₀
  atCheckpoint : ∀ (c : Choice T sites padded) (row : Prepared P),
    some row ∈ (checkpoints (P := P) context c).support →
    let S := row.2.2.operationsAt c.site P.index row.2.1
    let R := protected₀ (read row)
    row.2.2.start = ⟨true,(read row).state⟩ ∧
      S.kernel.draw = R.kernel.draw ∧ S.kernel.advance = R.kernel.advance ∧
      S.positiveObserved c.source = R.positiveObserved c.source

/-- An abort before or during the chosen source job remains a failed pair.
Live rows use the original selected source and the two forced slots. -/
theorem pairLaw_eq (replay : Replay I f C n normal ops init base component copy P context (W := W)) :
    (P.joint context).map P.score = pair₀ := by
  let after (c : Choice T sites padded) : Option (Row D₀) → PMF (Records seeds indices range)
    | none => PMF.pure Records.abort
    | some p => recordedAt (protected₀ p) ⟨true,p.state⟩ c
  have nativeLocal (p : Option (Row D₀)) :
      HeavySourceCost.localPair I f C n normal ops init base component copy p (W := W) =
        (sampleChoice T sites padded).bind fun
          | none => PMF.pure false
          | some c => (after c p).map Records.score := by
    cases p with
    | none =>
      symm
      exact (show (sampleChoice T sites padded).bind (fun
        | none => PMF.pure false
        | some c => (after c none).map Records.score) = PMF.pure false by
        rw [show (fun
          | none => PMF.pure false
          | some c => (after c none).map Records.score) = fun (_ : Option (Choice T sites padded)) =>
              PMF.pure false from funext fun c => by
                cases c <;> simp [after,PMF.pure_map,Records.abort,Records.score]]
        exact PMF.bind_const _ _)
    | some p =>
      exact (HeavySourceCost.localPair_eq I f C n normal ops init base component copy p).trans
        (sampledPair_choices (protected₀ p) ⟨true,p.state⟩)
  rw [scored_through_checkpoints P context, HeavySourceCost.pairLaw]
  refine Eq.trans ?_ (congrArg (PMF.bind before₀) (funext nativeLocal)).symm
  rw [PMF.bind_comm before₀ (sampleChoice T sites padded)]
  congr 1
  funext choice
  cases choice with
  | none => exact (PMF.bind_const _ _).symm
  | some c =>
    dsimp only
    rw [← replay.checkpoint c, PMF.bind_map,PMF.map_bind]
    rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    congr 1
    funext prepared live
    cases prepared with
    | none => rfl
    | some row =>
      obtain ⟨start,draw,advance,flags⟩ := replay.atCheckpoint c row live
      have same := recordedAt_of_steps (row.2.2.operationsAt c.site P.index row.2.1)
        (protected₀ (replay.read row)) row.2.2.start c draw advance flags
      exact congrArg (PMF.map Records.score) (same.trans
        (congrArg (fun s => recordedAt (protected₀ (replay.read row)) s c) start))

theorem pairMass_eq (replay : Replay I f C n normal ops init base component copy P context (W := W)) :
    P.pairMass context = HeavySourceCost.avgPair I f C n normal ops init base component copy (W := W) :=
  congrArg (fun μ : PMF Bool => (μ true).toReal)
    (pairLaw_eq I f C n normal ops init base component copy P context replay)

private abbrev normalWidth := (ProtocolGrid.normal_iff I.wire f n).mp normal
private abbrev bucket (_ : Fin contexts) : Fin n :=
  (ProtocolGrid.thresholdAt I.wire f n (normalWidth I f n normal) ((A I f).copies.pair n copy).1).1

variable (fingerprints : NativeSourceInversion.Fingerprints (d n) range)
  (endpoints : Readout (bucket (contexts := contexts) I f n normal copy) context (f n) fingerprints)

private abbrev decoded := family (bucket (contexts := contexts) I f n normal copy) context (f n) fingerprints endpoints

/-- Apply the external CHV guarantee to the actual mixed sender. Its
target-indexed endpoint readouts use the original source image, and the
only target-dependent input to the inverter is the native seed and tag. -/
theorem inversion_lower
    (replay : Replay I f C n normal ops init base component copy P context (W := W))
    (constant : ℕ+) (ε : ℝ) (positive : 0 < ε)
    (reached : ε ≤ HeavySourceCost.avgPair I f C n normal ops init base component copy (W := W))
    (chv : P.CHV context (decoded I f n normal copy context fingerprints endpoints).terminal constant)
    (run : InverterLaw d)
    (implemented : run n = (decoded I f n normal copy context fingerprints endpoints).transfer.inverterLaw) :
    ε^2 / ((constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 *
        (labelWidth n (d n) : ℝ)^2 * bucketBound n) - 1/(range : ℝ) ≤
      (inversionProbability f run n).toReal := by
  let S := decoded I f n normal copy context fingerprints endpoints
  let loss := (constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 * (labelWidth n (d n) : ℝ)^2
  have pair : ε ≤ P.pairMass context :=
    reached.trans_eq (pairMass_eq I f C n normal ops init base component copy P context replay).symm
  have original : ε^2/loss ≤ S.terminal.originalMass := chv.bound ε positive pair
  have heavy : ε^2/loss - bucketBound n/(range : ℝ) ≤ S.terminal.heavyMass := by
    linarith only [original, S.terminal.originalMass_le_witnessMass,
      S.terminal.witnessMass_eq, S.light_eq_fingerprint, S.fingerprintBudget.bound]
  have bucket_pos : 0 < bucketBound n := by unfold bucketBound; positivity
  have game := S.transfer.challengeSuccess_eq_inversionProbability run implemented
  have final := (div_le_div_of_nonneg_right (heavy.trans S.heavy_le_transfer) bucket_pos.le).trans
    ((S.transfer.change_of_measure bucket_pos).trans_eq game)
  have cancel : bucketBound n/(range : ℝ)/bucketBound n = 1/(range : ℝ) := by
    rw [div_div,mul_comm (range : ℝ),← div_div,div_self bucket_pos.ne']
  rw [sub_div,cancel,div_div] at final
  exact final

end Native

section Endpoint

open HeavySourceInversion

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (R : PublicStop.Rule) (n : ℕ)
  (normal : (ProtocolGrid.schedule I.wire f).normal n = true) (positive : 1 ≤ n)
  {contexts seeds range : ℕ}
  (pick : Fin contexts → Slot I f n normal) (context : PMF (Fin contexts))
  (fingerprints : NativeSourceInversion.Fingerprints (d n) range)
  (reindex : Fin seeds ≃ Fin fingerprints.experiment.seeds)

private abbrev endpointCut := fun θ => (pick θ).bucket
private abbrev endpointSchedule := schedule (d := d n) (endpointCut I f n normal pick) context
private abbrev endpointTarget := target (endpointCut I f n normal pick) context (f n)
  ((ProtocolGrid.normal_iff I.wire f n).mp normal) fingerprints reindex

/-- A returned native witness is checked against the protected source
prefix of the pair experiment, even when it was measured only after
the parent jobs, public mask and root trial. -/
theorem read_checked_at_source
    (v : (endpointSchedule I f n normal pick context).Context) (out : Return C (F.width n))
    (maskPrefix : Transcript) (packet : Message)
    (reached : SourceCompletion.boundary I.wire f n normal (pick v.1).copy ≤ out.protectedTranscript.length)
    (kept : out.protectedTranscript <+: maskPrefix)
    (atMask : maskPrefix.length =
      PreKeyExecution.boundary (ProtocolGrid.schedule I.wire f) n (pick v.1).copy)
    (extended : ∃ key, (maskPrefix ++ [(packet,key)]) <+: out.report.transcript)
    (valid : SampledWitness.Valid I f C R n (pick v.1).copy positive out.report) :
    ∃ p : HeavySourceContinuation.Tag n, (pick v.1).tag out.report = some p ∧
      ((pick v.1).lookup out.protectedTranscript p.index =
        some (List.ofFn (endpointTarget I f n normal pick context fingerprints reindex v)) →
        read pick context fingerprints reindex v out = some p.preimage) := by
  let s := pick v.1
  let post : Return C (F.width n) := ⟨maskPrefix,out.report⟩
  have unchanged : s.protectedWire maskPrefix = s.protectedWire out.protectedTranscript := by
    obtain ⟨tail,rfl⟩ := kept
    unfold Slot.protectedWire
    rw [MaskCandidates.protected_append I.wire f n normal s.copy _ _ reached]
  have lookup (z) : (pick v.1).lookup maskPrefix z = (pick v.1).lookup out.protectedTranscript z := by
    change s.lookup maskPrefix z = s.lookup out.protectedTranscript z
    unfold Slot.lookup
    rw [unchanged]
  obtain ⟨p,tag,verified⟩ :=
    read_checked pick context fingerprints reindex R positive v post valid atMask extended
  refine ⟨p,tag,fun matched => ?_⟩
  have same : read pick context fingerprints reindex v post =
      read pick context fingerprints reindex v out := by
    unfold HeavySourceInversion.read
    dsimp only [post]
    simp only [lookup]
  rw [← same]
  apply verified
  exact (lookup p.index).trans matched

end Endpoint

end
end OwfCommit.HeavyPairExtraction
