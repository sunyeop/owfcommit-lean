import V19HeavyOblivious
import V19HeavyCapturedReport
import V19HeavySourceCost

/-! The source coverage cost for the binding experiment. The circuit
realization is expressed on the actual (private index, function image)
readout at a posterior, before any heavy set or missed index is tested. -/
namespace OwfCommit.V19HeavyReadout

open NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open V19PrivateStopping V19CausalIH SourceStopExecution SourceStopExecution.Recorder
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut
open private OwfCommit.V19ReachedParentCount.expect_congr from V19ReachedParentCount
open private OwfCommit.V19SubtreeTupleLaw.expect_finsetSum from V19SubtreeTupleLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev J := (A I f).componentsPred n+1
private abbrev repeats := (A I f).repetitionsPred n+1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev slots := V19ProtectedMiss.sitesAt I f n
private abbrev indices := V19ProtectedMiss.indicesAt n
private abbrev seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b

variable (normal : (A I f).normal n = true) (b : ℕ)
  {W T padded estimates : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

local instance : Nonempty (Fin (seeds (d := d) n b)) := ⟨⟨0,by positivity⟩⟩

private abbrev Raw := V19RawSource.Raw T padded estimates (seeds (d := d) n b) (indices n) (2^b)
private abbrev Opts := Operations (slots I f n) padded C.memory estimates
  (seeds (d := d) n b) (indices n) (2^b) (Bits (d n))
private abbrev Capt := V19SourceCapture.Capture T padded C.memory estimates
  (seeds (d := d) n b) (indices n) (2^b)
private abbrev Pair := Option (Fin (indices n) × Bits (d n))
private abbrev fp := V19LoggedFingerprint.fingerprint (d n) b

variable (ops : Copy I f n → Transcript → C.Control → Opts I f C n b (padded := padded) (estimates := estimates))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates) →
    Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)

local notation "D₀" => (OwfCommit.V19HeavyCapturedCut.recording I f C n normal ops init base (W := W))
local notation "before₀" => (V19HeavyCapturedCut.before I f C n normal ops init base (W := W))
local notation "handoff₀" => (V19HeavyCapturedCut.handoff I f C n normal ops init base (W := W))
local notation "finish₀" => (V19HeavyCutLaw.finish I f C n normal ops init base positive L negate (W := W))
local notation "obs₀" => (V19HeavyReportCount.observation I f n)
local notation "table₀" => (V19MaskCandidates.heavyTable (sites := slots I f n) (indices := indices n)
  I.wire f n normal · (V19SourceExtraction.heavySlack n) ·)
local notation "fresh₀" => (V19HeavySourceCost.freshMissAt I f C n normal ops init base (W := W))

/-- Observe a fresh call to the physical preparation at its final read.
Failed stops and rejected basis outcomes both give the empty observation. -/
def basisObservation (R : Opts I f C n b (padded := padded) (estimates := estimates)) (site : Fin (slots I f n)) :
    Option (Fin C.memory) → Pair (d := d) n
  | none => none
  | some j => if R.accepted j then some (R.index site j,R.image site j) else none

private def freshBasis (R : Opts I f C n b (padded := padded) (estimates := estimates))
    (out : Capt (d := d) C n b (T := T) (padded := padded) (estimates := estimates)) : PMF (Option (Fin C.memory)) :=
  match out.terminal with
  | none => PMF.pure none
  | some (_,ρ) => (Quantum.basis (Quantum.rotate R.lookahead ρ)).map some

/-- Operational realization still required of the coherent source circuit.
Only the classical readout on a final call is compared, conditional on the
same capture. There is no projective measurement inserted into earlier calls. -/
def Readout (c : Fin (J I f n)) (i : Copy I f n) : Prop :=
  ∀ (p : Row (D₀ c)), some p ∈ (before₀ c i).support →
    ∀ out ∈ (V19SourceCapture.measure (T := T) (ops i p.transcript p.control) ⟨true,p.state⟩).support,
      ∀ site, ((finish₀ c i (handoff₀ c i p out)).map fun report => obs₀ i normal report site) =
        (freshBasis I f C n b (ops i p.transcript p.control) out).map
          (basisObservation I f C n b (ops i p.transcript p.control) site)

private def test (i : Copy I f n) (raw : Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
    (t : Transcript) (site : Fin (slots I f n)) (o : Pair (d := d) n) : Prop :=
  ∃ index y, o = some (index,y) ∧ y ∈ table₀ i t site index ∧
    V19LoggedCandidates.first (table₀ i t) (fp (d := d) n b) raw site ≠ some index.val

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
private theorem basis_test (i : Copy I f n) (t : Transcript)
    (R : Opts I f C n b (padded := padded) (estimates := estimates)) (matched : R.fingerprint = fp (d := d) n b)
    (out : Capt (d := d) C n b (T := T) (padded := padded) (estimates := estimates))
    (site : Fin (slots I f n)) (j : Option (Fin C.memory)) :
    test I f n normal b i (V19RawSource.rawLog out) t site (basisObservation I f C n b R site j) ↔
      V19HeavyMissPairs.freshMiss R (table₀ i t) site (out,j) := by
  cases j with
  | none => simp [test,basisObservation,V19HeavyMissPairs.freshMiss]
  | some j =>
    cases h : R.accepted j <;>
      simp [test,basisObservation,V19HeavyMissPairs.freshMiss,h,matched]

private theorem site_eq (c : Fin (J I f n)) (i : Copy I f n)
    (realizes : Readout I f C n normal b ops init base positive L negate c i (W := W))
    (p : Row (D₀ c)) (live : some p ∈ (before₀ c i).support)
    (matched : (ops i p.transcript p.control).fingerprint = fp (d := d) n b) (site : Fin (slots I f n)) :
    expect (V19SourceCapture.measure (T := T) (ops i p.transcript p.control) ⟨true,p.state⟩)
      (fun out => expect (finish₀ c i (handoff₀ c i p out)) (fun report =>
        if V19HeavyReportCount.tagMiss I f n i normal b (V19RawSource.rawLog out) p.transcript report site
          then 1 else 0)) = fresh₀ c i site (some p) := by
  let R := ops i p.transcript p.control
  let μ := V19SourceCapture.measure (T := T) R ⟨true,p.state⟩
  dsimp only [V19HeavySourceCost.freshMissAt]
  rw [← expect_indicator, V19HeavyMissPairs.freshCapture,expect_bind]
  apply OwfCommit.V19ReachedParentCount.expect_congr
  intro out seen
  let score (o : Pair (d := d) n) : ℝ≥0∞ :=
    if test I f n normal b i (V19RawSource.rawLog out) p.transcript site o then 1 else 0
  have same := congrArg (fun law => expect law score) (realizes p live out seen site)
  simp only [expect_map] at same
  refine same.trans ?_
  rw [expect_map]
  simp only [score,decide_eq_true_eq,basis_test I f C n normal b i p.transcript _ matched]
  unfold freshBasis
  cases out.terminal with
  | none => rfl
  | some u => cases u; rfl

/-- The concrete measured report cost equals the physical fresh-basis cost
under the per-site readout law. The same log remains in both tests. -/
theorem weighted_eq (c : Fin (J I f n)) (i : Copy I f n)
    (realizes : Readout I f C n normal b ops init base positive L negate c i (W := W))
    (matched : ∀ (p : Row (D₀ c)), some p ∈ (before₀ c i).support →
      (ops i p.transcript p.control).fingerprint = fp (d := d) n b) :
    expect (before₀ c i) (V19HeavyCapturedReport.tagAtPrefix I f C n normal b ops init base positive L negate c i) =
      V19HeavySourceCost.weightedMiss I f C n normal ops init base (W := W) c i := by
  rw [V19HeavySourceCost.weightedMiss_eq_expect]
  apply OwfCommit.V19ReachedParentCount.expect_congr
  intro p live
  cases p with
  | none => simp [V19HeavyCapturedReport.tagAtPrefix,V19HeavySourceCost.freshMissAt]
  | some p =>
    dsimp only [V19HeavyCapturedReport.tagAtPrefix]
    unfold V19HeavyReportCount.tagCount
    simp_rw [OwfCommit.V19SubtreeTupleLaw.expect_finsetSum]
    apply Finset.sum_congr rfl
    intro site _
    exact site_eq I f C n normal b ops init base positive L negate c i realizes p live (matched p live) site

/-- The remaining heavy-miss term of the native binding estimate has the
manuscript's two-stop bound when the recorder implements the readout. -/
theorem heavyMiss_le (c : Fin (J I f n)) (j : Fin (repeats I f n))
    (pad : slots I f n ≤ padded)
    (realizes : Readout I f C n normal b ops init base positive L negate c
      (V19MarkedDecomposition.componentCopies (A I f) n c j) (W := W))
    (matched : let i := V19MarkedDecomposition.componentCopies (A I f) n c j
      ∀ (p : Row (D₀ c)), some p ∈ (before₀ c i).support →
        (ops i p.transcript p.control).fingerprint = fp (d := d) n b) :
    let i := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19RecordedBindingBound.heavyMiss I f C n normal ops init base negate positive (fp (d := d) n b) L c j (W := W) ≤
      (padded : ℝ) * slots I f n / T +
      (T : ℝ) * V19HeavySourceCost.avgPair I f C n normal ops init base (W := W) c i := by
  let i := V19MarkedDecomposition.componentCopies (A I f) n c j
  let a := (padded : ℝ) * slots I f n / T
  let μ := V19HeavySourceCost.pairLaw I f C n normal ops init base (W := W) c i
  have bound := V19HeavyCapturedReport.heavyMiss_le I f C n normal b ops init base positive L negate c j (W := W)
  dsimp only at bound
  rw [weighted_eq I f C n normal b ops init base positive L negate c i realizes matched] at bound
  have live : ((before₀ c i).map Option.isSome) true ≤ 1 := PMF.coe_le_one _ _
  have final := (bound.trans (V19HeavySourceCost.weightedMiss_le_live I f C n normal ops init base c i pad)).trans
    (add_le_add ((mul_le_mul_of_nonneg_left live (show 0 ≤ ENNReal.ofReal a from zero_le)).trans_eq (mul_one _))
      (le_refl ((T : ℝ≥0∞) * μ true)))
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : 0 ≤ (T : ℝ) * (μ true).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hp)).mp
  rw [ENNReal.ofReal_add ha hp,ENNReal.ofReal_mul (Nat.cast_nonneg T),ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (μ.apply_ne_top true)]
  exact final

section Posterior

variable (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
local notation "observer" => (fun i t m c (_ : Raw (d := d) n b (T := T) (padded := padded)
  (estimates := estimates)) => factory i t m c)
local notation "D₁" => (OwfCommit.V19HeavyCapturedCut.recording I f C n normal ops init observer (W := W))
local notation "finish₁" => (V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate (W := W))

/-- For a root factory independent of the source log, it suffices to
implement the readout from the public prefix and the returned physical state.
The coherent preparation need not receive the capture, estimate or stop time. -/
theorem readout_of_posterior (c : Fin (J I f n)) (i : Copy I f n)
    (kernel : ∀ (t : Transcript) (ctrl : C.Control) (ρ : State C.memory) site,
      ((finish₁ c i (some ⟨t,ctrl,ρ,(D₁ c).initial⟩)).map fun r => obs₀ i normal r site) =
        ((Quantum.basis (Quantum.rotate (ops i t ctrl).lookahead ρ)).map some).map
          (basisObservation I f C n b (ops i t ctrl) site)) :
    Readout I f C n normal b ops init observer positive L negate c i (W := W) := by
  intro p _ out _ site
  cases term : out.terminal with
  | none =>
    simp [V19HeavyCapturedCut.handoff,term,freshBasis,V19HeavyCapturedCut.finish_none,basisObservation,
      V19HeavyReportCount.observation,PMF.pure_map]
  | some u =>
    obtain ⟨estimate,ρ⟩ := u
    simp only [V19HeavyCapturedCut.handoff,term,Option.map_some,freshBasis]
    rw [V19HeavyOblivious.finish_memory_eq I f C n normal ops init factory positive L negate c i _ (D₁ c).initial]
    exact kernel p.transcript p.control ρ site

end Posterior

end
end OwfCommit.V19HeavyReadout

