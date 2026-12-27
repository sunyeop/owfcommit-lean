import OwfCommit.Binding.Reduction.RecordedBindingBound
import OwfCommit.Binding.SavedAtMask
import OwfCommit.Binding.FiniteMean
import OwfCommit.Recording.Roots.ReachedParentCount

/-! Evaluate the recorded heavy-source error on the source-cut distribution.
The public mask and the reflected opening are sampled after this cut. -/
namespace OwfCommit.HeavyCutLaw

open PrefixExecution NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey NativeCoverage
open PrivateStopping CausalIH
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.ParentCountingLaw.guarded OwfCommit.ParentCountingLaw.choose from OwfCommit.Binding.SecondPhase.ParentCountingLaw
open private OwfCommit.SourceMiss.lookahead from OwfCommit.Recording.Coverage.SourceMiss
open private OwfCommit.ReachedParentCount.expect_congr from OwfCommit.Recording.Roots.ReachedParentCount
open private OwfCommit.SubtreeTupleLaw.expect_finsetSum from OwfCommit.Trees.SubtreeTupleLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Word := Bits (F.width n)

variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := RawSource.Raw T padded estimates seeds indices fingerprints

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

open FreshParent (LeafPast sourceRows tape blankParents sourceCut)
open ParentJobCoins (jobs)
open ParentCountingLaw (freshJobs)
open NativeTape.Reader (firstParents)

private abbrev recording (c : Fin (J I f n)) : Recording C :=
  OwfCommit.ParentCountingLaw.guarded I f C n normal physical initial root c (W := W)

local notation "D₀" => (recording I f C n normal ops init base (W := W))
local notation "R₀" => (ExchangeGrammar.rule I.wire f)
local notation "choose₀" => (OwfCommit.ParentCountingLaw.choose I f C n normal physical initial root (W := W))


abbrev Masked (c : Fin (J I f n)) := PostMaskCut.Masked C (D₀ c).Memory

/-- The row immediately after the actual stopped source recordings. -/
def sourceLaw (c : Fin (J I f n)) (i : Copy I f n) : PMF (Option (Row (D₀ c))) :=
  (PMF.uniformOfFintype (LeafPast I.wire f n normal i)).bind fun leaf =>
    sourceRows I.wire f (D₀ c) R₀ n normal i (choose₀ c) (componentActive (A I f) n c)
      (FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i))

/-- Finish the parent jobs and sample the sender's adaptive mask. -/
def toMask (c : Fin (J I f n)) (i : Copy I f n) (p : Option (Row (D₀ c))) :
    PMF (Option (Masked I f C n normal ops init base c (W := W))) :=
  (freshJobs (D₀ c) R₀ n (jobs I.wire f n normal i) (sourceCut I.wire f n normal i) p).bind
    (RootCoverage.sendAtMask I f C n normal physical initial root c i (W := W))

local notation "S₀" => (sourceLaw I f C n normal ops init base (W := W))
local notation "M₀" => (toMask I f C n normal ops init base (W := W))

theorem mask_law (c : Fin (J I f n)) (i : Copy I f n) :
    RootCoverage.preRootLaw I f C n normal physical initial root c i (W := W) =
      (S₀ c i).bind (M₀ c i) := by
  rw [ParentCountingLaw.guarded_job_law]
  simp only [sourceLaw,PMF.bind_bind]
  rfl

private abbrev saved (c : Fin (J I f n)) (i : Copy I f n) (t : Transcript) (m : (D₀ c).Memory) :=
  MaskCandidates.saved (sites := sites) I.wire f n normal i slack fingerprint t
    (RawSource.erase (m.sources i))

local notation "saved₀" => (saved I f C n normal ops init base slack fingerprint (W := W))

theorem source_clock (c : Fin (J I f n)) (i : Copy I f n) {p}
    (reached : some p ∈ (S₀ c i).support) :
    p.transcript.length = sourceCut I.wire f n normal i := by
  obtain ⟨leaf,_,atSource⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  exact FreshParent.sourceRows_clock I.wire f (D₀ c) R₀ n normal i (choose₀ c)
    (componentActive (A I f) n c) _ atSource

theorem toMask_prefix (c : Fin (J I f n)) (i : Copy I f n) {p mask}
    (sampled : some mask ∈ (M₀ c i p).support) :
    ∃ q, p = some q ∧ q.transcript <+: mask.transcript ∧ q.memory = mask.memory := by
  obtain ⟨last,afterParents,atMask⟩ := (PMF.mem_support_bind_iff _ _ _).mp sampled
  cases last with
  | none => simp [RootCoverage.sendAtMask] at atMask
  | some last =>
    obtain ⟨out,_,found⟩ := (PMF.mem_support_map_iff _ _ _).mp atMask
    rcases out with _ | ⟨packet,ctrl,state⟩
    · cases found
    · cases Option.some.inj found
      obtain ⟨q,rfl,earlier,mem⟩ := SavedAtMask.parents_preserve (D₀ c) R₀ n _ _ afterParents
      exact ⟨q,rfl,earlier,mem⟩

/-- The particular stopped source row that produced the mask has exactly
the same candidate lists at every source site. -/
theorem saved_toMask (c : Fin (J I f n)) (i : Copy I f n) {p}
    (reached : p ∈ (S₀ c i).support) {mask}
    (sampled : some mask ∈ (M₀ c i p).support) :
    ∃ q, p = some q ∧ saved₀ c i mask.transcript mask.memory = saved₀ c i q.transcript q.memory := by
  obtain ⟨q,rfl,earlier,mem⟩ := toMask_prefix I f C n normal ops init base c i sampled
  refine ⟨q,rfl,?_⟩
  obtain ⟨suffix,extension⟩ := earlier
  unfold saved
  rw [← extension,← mem]
  exact MaskCandidates.saved_append (sites := sites) I.wire f n normal i slack fingerprint _ _ _
    (source_clock I f C n normal ops init base c i reached).ge

variable (L : InstrumentReflection.Implementation C) (negate : Bool)

private abbrev Reports := Option (SampledWitness.Report C (F.width n))

/-- The measured reflected report, including abort. -/
def reports (c : Fin (J I f n)) (i : Copy I f n) :
    Option (Masked I f C n normal ops init base c (W := W)) → PMF (Reports (F := F) C n)
  | none => PMF.pure none
  | some m => (OwfCommit.SourceMiss.lookahead I f C n normal ops init base c i L negate positive m).map Prod.snd

local notation "reports₀" => (reports I f C n normal ops init base positive L negate (W := W))

/-- Continue a single physical source cut to one measured opening. -/
def finish (c : Fin (J I f n)) (i : Copy I f n) (p : Option (Row (D₀ c))) :
    PMF (Reports (F := F) C n) := (M₀ c i p).bind (reports₀ c i)

/-- Every returned witness verifies on an actual mask descended from the
sampled source row, and extends that mask by its actual key packet. -/
theorem finish_report (c : Fin (J I f n)) (i : Copy I f n) {p : Row (D₀ c)}
    (reached : some p ∈ (S₀ c i).support) {q : SampledWitness.Report C (F.width n)}
    (seen : some q ∈ (finish I f C n normal ops init base positive L negate c i (some p)).support) :
    SampledWitness.Valid I f C R₀ n i positive q ∧ ∃ t mask key,
      p.transcript <+: t ∧ t.length = PreKeyExecution.boundary (A I f) n i ∧
      (t ++ [(mask,key)]) <+: q.transcript := by
  obtain ⟨m,hm,returned⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  cases m with
  | none => simp [reports] at returned
  | some m =>
    obtain ⟨out,hout,hq⟩ := (PMF.mem_support_map_iff _ _ _).mp returned
    obtain ⟨st,r⟩ := out
    dsimp only at hq
    subst r
    have live : some m ∈ (RootCoverage.preRootLaw I f C n normal physical initial root c i (W := W)).support := by
      rw [mask_law]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨some p,reached,hm⟩
    obtain ⟨p',same,earlier,_⟩ := toMask_prefix I f C n normal ops init base c i hm
    obtain rfl := Option.some.inj same
    obtain ⟨key,extended⟩ := SourceMiss.lookahead_prefix I f (D₀ c) R₀ n i normal L negate positive W
      _ _ _ _ _ _ hout
    exact ⟨LookaheadWitness.successful I f (D₀ c) R₀ n i normal L negate positive W _ _ _ _ _ _ hout,
      m.transcript,m.packet,key,earlier,SourceMiss.preRoot_clock I f C n normal ops init base c i live,extended⟩

private abbrev missed (i : Copy I f n) (sets : ℕ → Finset Message)
    (id : ℕ) (r : Reports (F := F) C n) :=
  SourceMiss.heavyMiss I f R₀ n i normal positive
    (MaskCandidates.heavyLeaf I.wire f n normal i slack) sets id r

local notation "missed₀" => (missed I f C n normal positive slack)

private abbrev atRow (c : Fin (J I f n)) (i : Copy I f n) (p : Option (Row (D₀ c))) :
    ℕ → Finset Message := p.elim (fun _ => ∅) (fun q => saved₀ c i q.transcript q.memory)

local notation "atRow₀" => (atRow I f C n normal ops init base slack fingerprint (W := W))

private def indicator (i : Copy I f n) (sets : ℕ → Finset Message) (id : ℕ)
    (r : Reports (F := F) C n) : ℝ≥0∞ := if missed₀ i sets id r then 1 else 0

local notation "ind₀" => (indicator I f C n normal positive slack)

private abbrev maskScore (c : Fin (J I f n)) (i : Copy I f n) (id : ℕ)
    (m : Option (Masked I f C n normal ops init base c (W := W))) : ℝ≥0∞ :=
  m.elim 0 fun z => ((OwfCommit.SourceMiss.lookahead I f C n normal ops init base c i L negate positive z).map
    (fun x => decide (missed₀ i (saved₀ c i z.transcript z.memory) id x.2))) true

local notation "score₀" => (maskScore I f C n normal ops init base positive slack fingerprint L negate (W := W))

/-- Exact single-site probability, retaining the dependence between the stopped
record, the chosen mask, and the measured report. -/
theorem site_eq (c : Fin (J I f n)) (i : Copy I f n) (id : ℕ) :
    ENNReal.ofReal (SourceMiss.physicalHeavyMiss I f C n normal ops init base c i L negate positive
      (fun _ => MaskCandidates.heavyLeaf I.wire f n normal i slack)
      (fun m => MaskCandidates.heavyTable (sites := sites) (indices := indices) I.wire f n normal i slack m.transcript)
      (fun _ => fingerprint) id (W := W)) =
    expect (S₀ c i) (fun p => expect (finish I f C n normal ops init base positive L negate c i p)
      (ind₀ i (atRow₀ c i p) id)) := by
  let μ := RootCoverage.preRootLaw I f C n normal physical initial root c i (W := W)
  let e := RootCoverage.preRootIndex I f C n normal physical initial root c i (W := W)
  have finite (m) : score₀ c i id m ≠ ⊤ := by
    cases m with
    | none => exact ENNReal.zero_ne_top
    | some z => exact PMF.apply_ne_top _ _
  change ENNReal.ofReal (MarkedMass.mean μ e _) = _
  trans expect μ (score₀ c i id)
  · convert FiniteMean.ofReal_mean μ e (score₀ c i id) finite using 2
    apply congrArg (MarkedMass.mean μ e)
    funext m
    cases m with
    | none => exact ENNReal.toReal_zero.symm
    | some m => rfl
  · change expect (RootCoverage.preRootLaw ..) _ = _
    rw [mask_law,expect_bind]
    apply OwfCommit.ReachedParentCount.expect_congr
    intro p hp
    unfold finish
    rw [expect_bind]
    apply OwfCommit.ReachedParentCount.expect_congr
    intro m hm
    cases m with
    | none => simp [maskScore,reports,indicator,missed,SourceMiss.heavyMiss]
    | some m =>
      obtain ⟨q,rfl,h⟩ := saved_toMask I f C n normal ops init base slack fingerprint c i hp hm
      simp only [maskScore,Option.elim_some,reports,expect_map,atRow]
      rw [h,← expect_indicator]
      simp only [decide_eq_true_eq,indicator]

/-- Number of heavy sites omitted by the recorder in one measured opening. -/
def missCount (i : Copy I f n) (sets : ℕ → Finset Message) (r : Reports (F := F) C n) : ℝ≥0∞ :=
  ∑ id : SourceMiss.sourceIds I f n i normal, ind₀ i sets id.val r

/-- The heavy-source remainder of the binding theorem is the expected count on
the actual stopped rows and their continuations. A single report can miss
more than one heavy site. -/
theorem heavyMiss_eq (c : Fin (J I f n)) (j : Fin (s I f n)) :
    let i := MarkedDecomposition.componentCopies (A I f) n c j
    let σ := TreeSourceExtraction.heavySlack n
    ENNReal.ofReal (RecordedBindingBound.heavyMiss I f C n normal ops init base negate positive
      fingerprint L c j (W := W)) =
      expect (S₀ c i) (fun p => expect (finish I f C n normal ops init base positive L negate c i p)
        (missCount I f C n normal positive σ i (atRow I f C n normal ops init base σ fingerprint c i p))) := by
  classical
  dsimp only
  unfold RecordedBindingBound.heavyMiss missCount
  rw [ENNReal.ofReal_sum_of_nonneg]
  · simp_rw [OwfCommit.SubtreeTupleLaw.expect_finsetSum]
    apply Finset.sum_congr rfl
    intro id _
    exact site_eq I f C n normal ops init base positive _ fingerprint L negate c _ id.val
  · intro id _
    unfold SourceMiss.physicalHeavyMiss MarkedMass.mean
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg ENNReal.toReal_nonneg
    exact (show ∀ (m : Option _), (0 : ℝ) ≤ m.elim 0 _ from fun m => by
      cases m with
      | none => exact le_rfl
      | some z => exact ENNReal.toReal_nonneg) _

end
end OwfCommit.HeavyCutLaw
