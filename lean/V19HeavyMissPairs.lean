import V19HeavySourceContinuation
import NativeSourcePair

/-! Charge a heavy miss on the raw stopped source log to the actual
two-stop replay. The heavy table is used only by the scores. -/
namespace OwfCommit.V19HeavyMissPairs

open ProverInstruments SourceStopExecution SourceStopExecution.Recorder SourceRecordCounting
open NativeSourcePair
open scoped Classical ENNReal
noncomputable section

section Replay

variable {S O Last : Type} {padded : ℕ} {K L : Kernel S O padded}

private theorem checkpoint_eq (draw : K.draw = L.draw) (advance : K.advance = L.advance)
    (s : S) (T : ℕ) (tape : Fin T → Fin padded) (j : Fin T) :
    K.checkpoint s T tape j = L.checkpoint s T tape j := by
  induction T generalizing s with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Kernel.checkpoint, Fin.cases_zero]
    · simp only [Kernel.checkpoint, Fin.cases_succ, draw, advance, ih]

private theorem pairTo_eq (draw : K.draw = L.draw) (advance : K.advance = L.advance)
    (last : S → Fin padded → PMF Last) (s : S) (T : ℕ)
    (tape : Fin T → Fin padded) (i j : Fin T) :
    pairTo K last s T tape i j = pairTo L last s T tape i j := by
  induction T generalizing s with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [pairTo, Fin.cases_zero]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [pairTo, Fin.cases_succ, Fin.cases_zero, draw, advance, checkpoint_eq draw advance]
    · simp only [pairTo, Fin.cases_succ, draw, advance, ih]

end Replay

section CoarseReplay

variable {sites padded d estimates seeds indices fingerprints T : ℕ} {Image : Type}
variable (R : Operations sites padded d estimates seeds indices fingerprints Image)
variable [Nonempty (Fin seeds)]

local notation "Log" => V19SourceCapture.Records padded estimates seeds indices fingerprints
local notation "Observed" => Option (Fin seeds × Record indices fingerprints)

def readTerminal (c : Fin padded) : Option (Fin estimates × State d) → PMF Observed
  | none => PMF.pure none
  | some (_, ρ) => (Quantum.basis (Quantum.rotate R.lookahead ρ)).bind fun a =>
      (PMF.uniformOfFintype (Fin seeds)).map fun g => some (g, R.read c g a)

private theorem terminal_coarse_eq (s : Memory d) (c : Fin padded) :
    (R.stopEstimate s).bind (readTerminal R c) = (R.draw s c).map Operations.observed := by
  rw [Operations.observed_law, Operations.fresh_eq, PMF.bind_bind]
  congr 1
  funext o
  cases o with
  | none => simp [readTerminal, PMF.pure_bind]
  | some result =>
    obtain ⟨i, ρ⟩ := result
    simp [readTerminal, PMF.bind_map, Function.comp_def]

def atStopCoarse (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) :
    PMF (Fin T × Log × Fin padded × Observed) :=
  (V19SourceCapture.atStop R s tape j).bind fun p =>
    (readTerminal R (tape j) p.terminal).map fun o => (p.stop, p.records, tape j, o)

theorem atStopCoarse_eq_run (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) :
    atStopCoarse R s tape j = (R.kernel.logged.run (s, []) T tape).map fun out =>
      (j, (List.ofFn fun k => (tape k, out k)).take j.val, tape j, Operations.observed (out j)) := by
  let K := R.kernel.logged
  let first : Memory d × Log := (s, [])
  have joint := K.checkpoint_marginal first tape j
  have fstMap (p : Memory d × Log) :
      ((K.draw p (tape j)).map (p, ·)).map Prod.fst = PMF.pure p := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  have prefixLaw := congrArg (PMF.map (Prod.fst : (Memory d × Log) ×
      Outcome estimates seeds indices fingerprints → Memory d × Log)) joint
  simp only [PMF.map_bind, fstMap, PMF.bind_pure, PMF.map_comp, Function.comp_def] at prefixLaw
  have h := congrArg (PMF.map (fun p : (Memory d × Log) × Outcome estimates seeds indices fingerprints =>
      (j, p.1.2, tape j, Operations.observed p.2))) joint
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  have observedPrefix (out : Fin T → Outcome estimates seeds indices fingerprints) :
      (K.before first tape out j).2 = (List.ofFn fun k => (tape k, out k)).take j.val := by
    simp only [K, first, Kernel.logged_before, List.nil_append]
  simp_rw [← observedPrefix]
  rw [h]
  unfold atStopCoarse
  rw [V19SourceCapture.atStop_eq_virtual, PMF.bind_bind]
  simp_rw [← observedPrefix]
  simp only [PMF.bind_map, Function.comp_def]
  change ((K.run first T tape).bind
    ((fun p : Memory d × Log => (R.stopEstimate p.1).bind fun x =>
        (readTerminal R (tape j) x).map (fun o => (j,p.2,tape j,o))) ∘
      fun out => K.before first tape out j)) = _
  rw [← PMF.bind_map, prefixLaw]
  congr 1
  funext p
  have he := congrArg (PMF.map (fun o : Observed => (j,p.2,tape j,o)))
    (terminal_coarse_eq R p.1 (tape j))
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, K, Kernel.logged, Operations.kernel] using he
def measureCoarse [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    PMF (Fin T × Log × Fin padded × Observed) :=
  (PMF.uniformOfFintype (Fin T)).bind fun j =>
    (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape => atStopCoarse R s tape j

theorem measureCoarse_eq_run [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    measureCoarse (T := T) R s = (PMF.uniformOfFintype (Fin T)).bind fun j =>
      (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
        (R.kernel.logged.run (s, []) T tape).map fun out =>
          (j, (List.ofFn fun k => (tape k, out k)).take j.val, tape j, Operations.observed (out j)) := by
  simp only [measureCoarse, atStopCoarse_eq_run]


/-- Replacing the unused stop entry changes neither the raw prefix nor its estimate. -/
private theorem atStop_update (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) (c : Fin padded) :
    V19SourceCapture.atStop R s (Function.update tape j c) j = V19SourceCapture.atStop R s tape j := by
  let K := R.kernel.logged
  let first : Memory d × Log := (s, [])
  have form (t : Fin T → Fin padded) :
      V19SourceCapture.atStop R s t j = (K.checkpoint first T t j).bind fun p =>
        (R.stopEstimate p.1).map fun terminal => ⟨j,p.2,terminal⟩ := by
    let f := fun p : Memory d × Log => (R.stopEstimate p.1).map fun terminal =>
      (⟨j,p.2,terminal⟩ : V19SourceCapture.Capture T padded d estimates seeds indices fingerprints)
    have h := congrArg (PMF.map (Prod.fst : (Memory d × Log) ×
        Outcome estimates seeds indices fingerprints → Memory d × Log))
      (K.checkpoint_marginal first t j)
    have fstMap (p : Memory d × Log) :
        ((K.draw p (t j)).map (p, ·)).map Prod.fst = PMF.pure p := by
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    simp only [PMF.map_bind, fstMap, PMF.bind_pure, PMF.map_comp, Function.comp_def] at h
    rw [V19SourceCapture.atStop_eq_virtual, ← h, PMF.bind_map]
    simp only [K, first, Function.comp_def, Kernel.logged_before, List.nil_append]
  rw [form, form, K.checkpoint_update]

private def swapStop (j : Fin T) : ((Fin T → Fin padded) × Fin padded) ≃
    ((Fin T → Fin padded) × Fin padded) := by
  let f := fun p : (Fin T → Fin padded) × Fin padded => (Function.update p.1 j p.2, p.1 j)
  have hf : Function.Involutive f := by
    intro p
    apply Prod.ext
    · funext k
      by_cases h : k = j
      · subst k; simp [f]
      · simp [f, Function.update_of_ne h]
    · simp [f]
  exact hf.toPerm f

theorem measureCoarse_eq_independent [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    measureCoarse (T := T) R s = (V19SourceCapture.measure R s).bind fun p =>
      (PMF.uniformOfFintype (Fin padded)).bind fun c =>
        (readTerminal R c p.terminal).map fun o => (p.stop, p.records, c, o) := by
  unfold measureCoarse V19SourceCapture.measure
  simp only [PMF.bind_bind]
  congr 1
  funext j
  let f := fun c (p : V19SourceCapture.Capture T padded d estimates seeds indices fingerprints) =>
    (readTerminal R c p.terminal).map fun o => (p.stop, p.records, c, o)
  let F := fun u : (Fin T → Fin padded) × Fin padded =>
    (V19SourceCapture.atStop R s u.1 j).bind (f (u.1 j))
  let e : ((Fin T → Fin padded) × Fin padded) ≃ _ := swapStop j
  have hfun : F ∘ e = fun u => (V19SourceCapture.atStop R s u.1 j).bind (f u.2) := by
    funext ⟨t,c⟩
    change (V19SourceCapture.atStop R s (Function.update t j c) j).bind
      (f (Function.update t j c j)) = _
    simp only [atStop_update, Function.update_self]
  have h := congrArg (fun μ => PMF.bind μ F) (PermutationDecoder.map_uniform e)
  rw [PMF.bind_map, hfun] at h
  simp only [NativeTape.Reader.uniform_pair, PMF.bind_bind, PMF.bind_map, Function.comp_def, F,
    PMF.bind_const] at h
  unfold atStopCoarse
  change ((PMF.uniformOfFintype (Fin T → Fin padded)).bind fun t =>
    (V19SourceCapture.atStop R s t j).bind (f (t j))) = _
  rw [← h]
  congr 1
  funext tape
  exact PMF.bind_comm _ _ _

end CoarseReplay

section Recorder

variable {sites padded d estimates seeds indices fingerprints T : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)
  (heavy : Fin sites → Fin indices → Finset Image) [Nonempty (Fin seeds)]

private abbrev withHeavy := {R with heavy := heavy}
local notation "Raw" => V19RawSource.Raw T padded estimates seeds indices fingerprints
local notation "Capture" => V19SourceCapture.Capture T padded d estimates seeds indices fingerprints
local notation "Out" => Outcome estimates seeds indices fingerprints

/-- Changing the heavy table preserves both checkpoints of the physical replay. -/
theorem sampledFull_with_heavy (s : Memory d) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    NativeSourcePair.sampledFull (withHeavy R heavy) s T =
      NativeSourcePair.sampledFull R s T := by
  unfold NativeSourcePair.sampledFull
  congr 1
  funext ij
  congr 1
  funext c
  split
  · congr 1
    funext tape
    dsimp only
    let fixed := force tape ij.1 ij.2 c
    have same := pairTo_eq (K := (withHeavy R heavy).kernel.logged)
      (L := R.kernel.logged) rfl rfl (fun p _ => NativeSourcePair.terminal R p.1)
        (s, []) T fixed ij.1 ij.2
    exact congrArg (PMF.map (Option.map fun pair =>
      (⟨ij,c,fixed,pair⟩ : NativeSourcePair.Sample T d padded estimates seeds indices fingerprints))) same
  · rfl

/-- A terminal basis read on the state returned by the source recorder,
retaining the original stop, log and post-estimate state. -/
def freshCapture (s : Memory d) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    PMF (Capture × Option (Fin d)) :=
  (V19SourceCapture.measure (T := T) R s).bind fun p =>
    (match p.terminal with
    | none => PMF.pure none
    | some (_,ρ) => (Quantum.basis (Quantum.rotate R.lookahead ρ)).map some).map (p, ·)

theorem freshCapture_log (s : Memory d) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    (freshCapture (T := T) R s).map (fun z => (z.1.stop,z.1.records,z.2)) =
      (withHeavy R heavy).stoppedWithLog s := by
  unfold freshCapture
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [← V19SourceCapture.measure_with_heavy R heavy s]
  exact V19SourceCapture.measure_fresh_eq_stoppedWithLog (withHeavy R heavy) s

def freshMiss (site : Fin sites) (z : Capture × Option (Fin d)) : Prop :=
  match z.2 with
  | none => False
  | some j => R.accepted j = true ∧ R.image site j ∈ heavy site (R.index site j) ∧
      V19LoggedCandidates.first heavy R.fingerprint (V19RawSource.rawLog z.1) site ≠
        some (R.index site j).val

private theorem testsMiss_freshMiss (site : Fin sites) (z : Capture × Option (Fin d)) :
    (withHeavy R heavy).testsMiss site (z.1.stop,z.1.records,z.2) = decide (freshMiss R heavy site z) := by
  have same := V19LoggedCandidates.first_eq_capture (withHeavy R heavy) (V19RawSource.rawLog z.1) site
  change V19LoggedCandidates.first heavy R.fingerprint (V19RawSource.rawLog z.1) site =
    (withHeavy R heavy).kernel.savedLog z.1.records site at same
  apply Bool.eq_iff_iff.mpr
  rcases z with ⟨p, _ | j⟩
  · constructor
    · intro h
      exact False.elim (@of_decide_eq_true
        ((withHeavy R heavy).missed site ((withHeavy R heavy).kernel.savedLog p.records site) none)
        (Classical.propDecidable _) h)
    · intro h
      exact False.elim (@of_decide_eq_true (freshMiss R heavy site (p,none))
        (Classical.propDecidable _) h)
  · simp only [Operations.testsMiss, Operations.missed, freshMiss, same, ne_comm, decide_eq_true_eq]

/-- Total local miss mass on the raw capture is bounded by the sampling
term and distinct-index success on the actual replay. -/
theorem freshMiss_le_sampledPair (s : Memory d) [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (pad : sites ≤ padded) :
    (∑ c, V19SourceMiss.mass (freshCapture (T := T) R s) (freshMiss R heavy c)) ≤
      (padded : ℝ) * sites / T + (T : ℝ) *
        (((NativeSourcePair.sampledFull R s T).map
          (NativeSourcePair.score (withHeavy R heavy))) true).toReal := by
  have slots := (Fin.pos_iff_nonempty (n := T)).2 inferInstance
  have padding := (Fin.pos_iff_nonempty (n := padded)).2 inferInstance
  have bound := ((withHeavy R heavy).sourceRecording s T slots padding pad).bound
  change (withHeavy R heavy).leafMiss s T ≤ _ at bound
  rw [(withHeavy R heavy).leafMiss_eq_stopped, (withHeavy R heavy).pairProbability_eq_sampled,
    ← NativeSourcePair.sampledPair_eq_actual (withHeavy R heavy) s T,
    sampledFull_with_heavy R heavy s] at bound
  simp only [← freshCapture_log R heavy s, PMF.map_comp, Function.comp_def,
    testsMiss_freshMiss R heavy, V19SourceMiss.mass] at bound ⊢
  exact bound

/-- The corresponding bound for the event that some live source is missed. -/
theorem anyFreshMiss_le_sampledPair (s : Memory d) [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (pad : sites ≤ padded) :
    V19SourceMiss.mass (freshCapture (T := T) R s) (fun z => ∃ c, freshMiss R heavy c z) ≤
      (padded : ℝ) * sites / T + (T : ℝ) *
        (((NativeSourcePair.sampledFull R s T).map
          (NativeSourcePair.score (withHeavy R heavy))) true).toReal :=
  (V19SourceMiss.mass_le_sum _ _ (freshMiss R heavy) (fun _ _ h => h)).trans
    (freshMiss_le_sampledPair R heavy s pad)

omit [Nonempty (Fin seeds)] in
/-- Match a checked source tag to the terminal basis coordinate. The test
uses the first index from the very capture on this branch. -/
theorem freshMiss_of_matched_tag (p : Capture) (site : Fin sites) (j : Fin d)
    (z : Fin indices) (y : Image) (accept : R.accepted j = true)
    (index : R.index site j = z) (image : R.image site j = y)
    (mem : y ∈ heavy site z)
    (missing : V19LoggedCandidates.first heavy R.fingerprint (V19RawSource.rawLog p) site ≠ some z.val) :
    freshMiss R heavy site (p,some j) := by
  simpa only [freshMiss, index, image] using And.intro accept (And.intro mem missing)

omit [Nonempty (Fin seeds)] in
/-- A matched accepted opening yields the corresponding positive index for
every seed and either outcome of the repair flag. -/
theorem fresh_read_positive (site : Fin sites) (slot : Fin padded)
    (sameSite : slot.val = site.val) (j : Fin d) (g : Fin seeds) (e : Fin estimates) (ok : Bool)
    (accepted : R.accepted j = true) (mem : R.image site j ∈ heavy site (R.index site j)) :
    (withHeavy R heavy).positive slot (some (e,g,R.read slot g j,ok)) =
      some (R.index site j).val :=
  (withHeavy R heavy).read_heavy site slot sameSite g j accepted mem

/-- The later observed record charges either the first positive at a live
source or an ordered pair in the same tape and trace. -/
theorem charge_record (s : Memory d) (raw : Raw) (tape : Fin T → Fin padded)
    (out : Fin T → Out) (site : Fin sites) (z : ℕ)
    (prior : raw.records = ((withHeavy R heavy).kernel.logged.before (s,[]) tape out raw.stop).2)
    (sameSite : (tape raw.stop).val = site.val)
    (positive : (withHeavy R heavy).positive (tape raw.stop) (out raw.stop) = some z)
    (absent : V19LoggedCandidates.first heavy R.fingerprint raw site ≠ some z) :
    First (trace (sites := sites) (withHeavy R heavy).positive tape out) raw.stop ∨
      ∃ i, i < raw.stop ∧ tape i = tape raw.stop ∧
        NativeSourcePair.pairGood (withHeavy R heavy) (tape raw.stop) (out i)
          (Operations.observed (out raw.stop)) := by
  let tr := trace (sites := sites) (withHeavy R heavy).positive tape out
  have real : (tape raw.stop).val < sites := sameSite ▸ site.isLt
  have siteEq : (⟨(tape raw.stop).val,real⟩ : Fin sites) = site := Fin.ext sameSite
  have here : tr raw.stop = some (site,z) := by
    simp [tr, trace, real, positive, siteEq]
  have missing : saved tr raw.stop site ≠ some z := by
    change saved (trace (sites := sites) (withHeavy R heavy).kernel.positive tape out)
      raw.stop site ≠ some z
    rw [← (withHeavy R heavy).kernel.savedLog_before s tape out raw.stop site, ← prior]
    exact fun h => absent ((V19LoggedCandidates.first_eq_capture (withHeavy R heavy) raw site).trans h)
  rcases (uncovered_iff_saved tr raw.stop site z here).mpr missing with first | ⟨i,_,pair⟩
  · exact Or.inl first
  · have equal := pair_same_source (withHeavy R heavy).positive tape out i raw.stop pair
    exact Or.inr ⟨i,pair.1,equal,
      (NativeSourcePair.pairGood_iff_distinct (withHeavy R heavy) tape out i raw.stop
        (tape raw.stop) pair.1 real equal rfl).mpr pair⟩

end Recorder

section Protected

open NativeSenderOpening NativeTape.Reader NativeHonestTree V19PublicKey V19SampledWitness

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} {C : Circuit}
  (I : Index F) (f : FunctionFamily d) (rule : PublicStop.Rule) (n : ℕ)

private abbrev schedule := V19Grid.schedule I.wire f

variable (i : Fin ((schedule I f).copies.count n))
  (normal : (schedule I f).normal n = true) (positive : 1 ≤ n)

local notation "width" => V19Parameters.output n 0
local notation "slack" => V19SourceExtraction.heavySlack n

/-- A protected miss reported by a checked native reflection yields a
miss on the original source capture when its checked source tag is
represented by the accepted terminal basis coordinate. -/
theorem nativeFreshMiss_of_matched_tag {sites padded dim estimates seeds fingerprints T : ℕ}
    (ops : Operations sites padded dim estimates seeds (2^width) fingerprints (Bits (d n)))
    (p : V19SourceCapture.Capture T padded dim estimates seeds (2^width) fingerprints)
    (site : Fin sites) {id : ℕ} {N : NodeSpec}
    (scheduled : (firstSources (V19SourceClock.shape I.wire f n normal i))[site.val]? = some (id,N))
    {q : Report C (F.width n)} (valid : Valid I f C rule n i positive q)
    {t : Transcript} {mask : Message}
    (clock : t.length = V19PreKeyExecution.boundary (schedule I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : V19SourceMiss.heavyMiss I f rule n i normal positive
      (V19MaskCandidates.heavyLeaf I.wire f n normal i slack)
      (V19MaskCandidates.saved (sites := sites) I.wire f n normal i slack ops.fingerprint
        t (V19RawSource.rawLog p)) id (some q))
    (j : Fin dim) (accepted : ops.accepted j = true)
    (matched : (V19HeavySourceContinuation.tagAt I f n i normal site.val q).map
      (fun tag => (tag.index,f n tag.preimage)) = some (ops.index site j,ops.image site j)) :
    freshMiss ops (V19MaskCandidates.heavyTable I.wire f n normal i slack t) site (p,some j) := by
  obtain ⟨z,x,tag,mem,missing⟩ := V19HeavySourceContinuation.heavyMiss_tagAt
    I f rule n i normal positive slack ops.fingerprint (V19RawSource.rawLog p) valid
    site scheduled clock extended miss
  simp only [tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at matched
  exact freshMiss_of_matched_tag ops _ p site j z (f n x) accepted
    matched.1.symm matched.2.symm mem missing

end Protected
end
end OwfCommit.V19HeavyMissPairs
