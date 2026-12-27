import OwfCommit.Extraction.SelectedSourceIH
import OwfCommit.Recording.HeavySources.PairExtraction
import OwfCommit.Recording.HeavySources.ClockedOpening
import OwfCommit.Recording.HeavySources.BankSize

/-! Couple the native and CHV source recordings on reached coordinates.
The protected rows are retained in their common law throughout. -/
namespace OwfCommit.SelectedPairCoupling

open NativeIHSource NativeIHLocalReplay NativeIHRecordedReplay NativeSourcePair
open SourceStopExecution SourceStopExecution.Recorder ProverInstruments ClassicalInteraction
open PrivateStopping PublicHashKey KeyInjection NativeSenderOpening RecorderInstrument
open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader
open scoped Classical ENNReal ComplexOrder
noncomputable section

open private OwfCommit.HeavyPairExtraction.scored_through_checkpoints from OwfCommit.Recording.HeavySources.PairExtraction
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.ParentCountingLaw.choose from OwfCommit.Binding.SecondPhase.ParentCountingLaw

private theorem bind_supported {X Y : Type} (μ : PMF X) (f g : X → PMF Y)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  rw [← PMF.bindOnSupport_eq_bind μ f,← PMF.bindOnSupport_eq_bind μ g]
  exact congrArg (PMF.bindOnSupport μ) (funext fun x => funext fun live => h x live)

/-- Only the physical checkpoint supports and their actual draw branches
are consulted to compare the full virtual executions. -/
theorem run_eq_on_checkpoints {M O : Type} {padded : ℕ}
    (K L : Kernel M O padded) {T : ℕ} (s : M) (tape : Fin T → Fin padded)
    (step : ∀ j : Fin T, ∀ x ∈ (K.checkpoint s T tape j).support,
      (L.draw x (tape j) = K.draw x (tape j)) ∧
        ∀ o ∈ (K.draw x (tape j)).support,
          L.advance x (tape j) o = K.advance x (tape j) o) :
    L.run s T tape = K.run s T tape := by
  induction T generalizing s with
  | zero => rfl
  | succ T ih =>
    have first : s ∈ (K.checkpoint s (T+1) tape 0).support := by
      simp [Kernel.checkpoint]
    obtain ⟨same,advance⟩ := step 0 s first
    rw [Kernel.run,Kernel.run,same]
    apply bind_supported
    intro o seen
    rw [advance o seen]
    apply congrArg (PMF.map (@Fin.cons T (fun _ => O) o))
    apply ih
    intro j x live
    apply step j.succ x
    change x ∈ ((K.draw s (tape 0)).bind (fun out =>
      K.checkpoint (K.advance s (tape 0) out) T (Fin.tail tape) j)).support
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨o,seen,live⟩

private theorem score_imp {e sites padded estimates seeds indices range : ℕ}
    {Image : Type}
    (R S : Operations sites padded e estimates seeds indices range Image)
    (c : Fin padded)
    (retain : ∀ a z, R.positiveObserved c a = some z → S.positiveObserved c a = some z)
    (a b : Observed seeds indices range) :
    (record R c a b).score = true → (record S c a b).score = true := by
  intro good
  have test : R.positiveObserved c a ≠ none ∧ R.positiveObserved c b ≠ none ∧
      R.positiveObserved c a ≠ R.positiveObserved c b := of_decide_eq_true good
  apply decide_eq_true
  change S.positiveObserved c a ≠ none ∧ S.positiveObserved c b ≠ none ∧
    S.positiveObserved c a ≠ S.positiveObserved c b
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp test.1
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp test.2.1
  rw [hz,hw] at test
  rw [retain _ _ hz,retain _ _ hw]
  exact ⟨by simp,by simp,test.2.2⟩

private theorem bool_map_mono {X : Type} (μ : PMF X) {p q : X → Bool}
    (mono : ∀ x ∈ μ.support, p x = true → q x = true) :
    (μ.map p) true ≤ (μ.map q) true := by
  simp only [PMF.map_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases h : x ∈ μ.support
  · by_cases hp : p x = true
    · simp [hp,mono x h hp]
    · simp [Ne.symm hp]
  · rw [PMF.mem_support_iff,not_not] at h
    simp [h]

variable {e sites padded estimates seeds indices range T : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
/-- A pointwise comparison of positive flags retains which index was found,
so both distinct positive indices survive in the CHV score. -/
theorem recorded_le
    (R S : Operations sites padded e estimates seeds indices range Image)
    (s : Memory e) (choice : Choice T sites padded)
    (step : ∀ j : Fin T, ∀ x ∈ (R.kernel.checkpoint s T choice.schedule j).support,
      S.draw x (choice.schedule j) = R.draw x (choice.schedule j) ∧
      ∀ o ∈ (R.draw x (choice.schedule j)).support,
        S.advance x (choice.schedule j) o = R.advance x (choice.schedule j) o)
    (retain : ∀ a z, R.positiveObserved choice.source a = some z →
      S.positiveObserved choice.source a = some z) :
    ((recordedAt R s choice).map Records.score) true ≤
      ((recordedAt S s choice).map Records.score) true := by
  rw [recordedAt_run,recordedAt_run,run_eq_on_checkpoints R.kernel S.kernel _ _ step,
    PMF.map_comp,PMF.map_comp]
  apply bool_map_mono
  intro out _ score
  exact score_imp R S choice.source retain _ _ score

section Measurement

open Matrix
open scoped MatrixOrder
open private OwfCommit.SourceStopExecution.Quantum.projector OwfCommit.SourceStopExecution.Quantum.projector_adjoint
  OwfCommit.SourceStopExecution.Quantum.operation OwfCommit.SourceStopExecution.Quantum.action
  OwfCommit.SourceStopExecution.Quantum.enumeration from OwfCommit.Recording.SourceStopExecution

private theorem density_column_zero {d : ℕ} (ρ : State d) (j : Fin d)
    (absent : j ∉ (Quantum.basis ρ).support) (k : Fin d) :
    ρ.density j k = 0 ∧ ρ.density k j = 0 := by
  rw [PMF.mem_support_iff,not_not,Quantum.basis_apply] at absent
  have nn := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := j))).1
  have zero : (ρ.density j j).re = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp absent) nn
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.positive.nonneg
  change ρ.density = Mᴴ * M at hM
  rw [hM,Matrix.mul_apply,Complex.re_sum] at zero
  have squares : (∑ x, ‖M x j‖^2) = 0 := by
    simpa only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] using zero
  have zeros (x : Fin d) : M x j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖M i j‖)).mp squares x (Finset.mem_univ x)))
  rw [hM]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,zeros,star_zero,zero_mul,mul_zero,Finset.sum_const_zero,
    and_self]

variable {d : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

private theorem project_agree (ρ : State d) (a b : Fin d → Y)
    (same : ∀ x ∈ (Quantum.basis ρ).support, a x = b x) (y : Y) :
    OwfCommit.SourceStopExecution.Quantum.operation (Quantum.measure a) ρ y =
      OwfCommit.SourceStopExecution.Quantum.operation (Quantum.measure b) ρ y := by
  let P := OwfCommit.SourceStopExecution.Quantum.projector a y
  let Q := OwfCommit.SourceStopExecution.Quantum.projector b y
  change (∑ _ : Fin 1, P * ρ.density * Pᴴ) = ∑ _ : Fin 1, Q * ρ.density * Qᴴ
  simp only [Fintype.sum_unique,P,Q]
  rw [OwfCommit.SourceStopExecution.Quantum.projector_adjoint a y,
    OwfCommit.SourceStopExecution.Quantum.projector_adjoint b y]
  simp only [OwfCommit.SourceStopExecution.Quantum.projector]
  ext j k : 1
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases liveJ : j ∈ (Quantum.basis ρ).support
  · by_cases liveK : k ∈ (Quantum.basis ρ).support
    · rw [same j liveJ,same k liveK]
    · rw [(density_column_zero ρ k liveK j).2]
      simp
  · rw [(density_column_zero ρ j liveJ k).1]
    simp

omit [DecidableEq Y] in
private theorem operation_agree {I J : Instrument Y d} (ρ : State d)
    (same : ∀ y, OwfCommit.SourceStopExecution.Quantum.operation I ρ y =
      OwfCommit.SourceStopExecution.Quantum.operation J ρ y) (y : Y) :
    Quantum.posterior I ρ y = Quantum.posterior J ρ y := by
  have branch : (OwfCommit.SourceStopExecution.Quantum.action I).branch ρ
      (OwfCommit.SourceStopExecution.Quantum.enumeration y) =
      (OwfCommit.SourceStopExecution.Quantum.action J).branch ρ
        (OwfCommit.SourceStopExecution.Quantum.enumeration y) := by
    change OwfCommit.SourceStopExecution.Quantum.operation I ρ
      (OwfCommit.SourceStopExecution.Quantum.enumeration.symm (OwfCommit.SourceStopExecution.Quantum.enumeration y)) =
      OwfCommit.SourceStopExecution.Quantum.operation J ρ
      (OwfCommit.SourceStopExecution.Quantum.enumeration.symm (OwfCommit.SourceStopExecution.Quantum.enumeration y))
    simpa only [Equiv.symm_apply_apply] using same y
  have weight := congrArg (fun q : Operator d => q.trace.re) branch
  change (OwfCommit.SourceStopExecution.Quantum.action I).weight ρ
      (OwfCommit.SourceStopExecution.Quantum.enumeration y) =
      (OwfCommit.SourceStopExecution.Quantum.action J).weight ρ
        (OwfCommit.SourceStopExecution.Quantum.enumeration y) at weight
  have density : (Quantum.posterior I ρ y).density = (Quantum.posterior J ρ y).density := by
    simp only [Quantum.posterior,Action.posterior,branch,weight]
  generalize Quantum.posterior I ρ y = x at density ⊢
  generalize Quantum.posterior J ρ y = z at density ⊢
  cases x
  cases z
  cases density
  rfl

/-- On a reached state, values of the coarse decoder off Born support
cannot alter either the measured outcome or its uncomputed posterior. -/
theorem measurement_agree (ρ : State d) (a b : Fin d → Y)
    (same : ∀ x ∈ (Quantum.basis ρ).support, a x = b x) :
    Quantum.law (Quantum.measure a) ρ = Quantum.law (Quantum.measure b) ρ ∧
      ∀ y, Quantum.posterior (Quantum.measure a) ρ y = Quantum.posterior (Quantum.measure b) ρ y := by
  have op := project_agree ρ a b same
  refine ⟨?_,operation_agree ρ op⟩
  ext y
  rw [Quantum.law_apply,Quantum.law_apply]
  exact congrArg (fun M : Operator d => ENNReal.ofReal M.trace.re) (op y)

end Measurement

section Draw

variable {dim sites padded estimates seeds indices range : ℕ} {Image : Type} [Nonempty (Fin seeds)]

/-- Agreement only on coordinates with positive Born weight preserves
the next draw and the repair posterior for each supported outcome. -/
theorem draw_advance_agree (R S : Operations sites padded dim estimates seeds indices range Image)
    (s : Memory dim) (c : Fin padded)
    (estimate : S.estimate = R.estimate) (lookahead : S.lookahead = R.lookahead)
    (repair : S.repair = R.repair)
    (read : s.alive = true → ∀ e : Fin estimates,
      some e ∈ (Quantum.law R.estimate s.state).support →
      ∀ (g : Fin seeds) x, x ∈ (Quantum.basis (R.prepared s.state e)).support →
        S.read c g x = R.read c g x) :
    S.draw s c = R.draw s c ∧ ∀ out ∈ (R.draw s c).support, S.advance s c out = R.advance s c out := by
  have prep (e : Fin estimates) : S.prepared s.state e = R.prepared s.state e := by
    rw [Operations.prepared, Operations.prepared,lookahead,estimate]
  have mid (live : s.alive = true) (e : Fin estimates)
      (arrived : some e ∈ (Quantum.law R.estimate s.state).support) (g : Fin seeds) :
      Quantum.law (Quantum.measure (S.read c g)) (S.prepared s.state e) =
        Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e) ∧
      ∀ z, S.repairedInput s.state e c g z = R.repairedInput s.state e c g z := by
    have same := measurement_agree (R.prepared s.state e) (S.read c g) (R.read c g) (read live e arrived g)
    refine ⟨(congrArg (Quantum.law (Quantum.measure (S.read c g))) (prep e)).trans same.1,fun z => ?_⟩
    rw [Operations.repairedInput, Operations.repairedInput,lookahead,prep,same.2 z]
  cases alive : s.alive with
  | false =>
    refine ⟨by simp [Operations.draw,alive],?_⟩
    intro out live
    simp only [Operations.draw,alive,Bool.not_false,ite_true,PMF.mem_support_pure_iff] at live
    subst out
    rfl
  | true =>
    constructor
    · simp only [Operations.draw,alive,Bool.not_true,Bool.false_eq_true,ite_false,estimate]
      apply bind_supported
      intro e live
      cases e with
      | none => rfl
      | some e =>
        apply congrArg (PMF.bind _)
        funext g
        obtain ⟨law,post⟩ := mid alive e live g
        simp only [law,post,repair]
    · intro out live
      cases out with
      | none => rfl
      | some payload =>
        rcases payload with ⟨e,g,z,ok⟩
        simp only [Operations.draw,alive,Bool.not_true,Bool.false_eq_true,ite_false] at live
        obtain ⟨res,possible,result⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
        have measured : res = some e := by
          cases res with
          | none => simp at result
          | some e' =>
            obtain ⟨g',_,afterSeed⟩ := (PMF.mem_support_bind_iff _ _ _).mp result
            obtain ⟨z',_,afterCoarse⟩ := (PMF.mem_support_bind_iff _ _ _).mp afterSeed
            obtain ⟨ok',_,ends⟩ := (PMF.mem_support_map_iff _ _ _).mp afterCoarse
            cases Option.some.inj ends
            rfl
        rw [measured] at possible
        obtain ⟨_,post⟩ := mid alive e possible g
        simp only [Operations.advance,repair,post]

end Draw

section CapturedSupport

open private OwfCommit.SourceCapture.prefix_eq_checkpoint from OwfCommit.Recording.Coverage.SourceCapture

private theorem logged_checkpoint_map {dim sites padded estimates seeds indices range : ℕ} {Image : Type}
    [Nonempty (Fin seeds)] (R : Operations sites padded dim estimates seeds indices range Image)
    (start : Memory dim) (log : SourceCapture.Records padded estimates seeds indices range)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    (R.kernel.logged.checkpoint (start,log) T tape j).map Prod.fst =
      R.kernel.checkpoint start T tape j := by
  induction T generalizing start log with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Kernel.checkpoint,PMF.pure_map]
    · simp only [Kernel.checkpoint,Fin.cases_succ,PMF.map_bind,Kernel.logged,Operations.kernel]
      apply congrArg (PMF.bind _)
      funext out
      exact ih (R.advance start (tape 0) out) _ (Fin.tail tape) k

/-- Every reached live post-estimate pair coordinate occurs as an outcome
of the very same physical source capture at that tape and stop. -/
theorem capture_of_checkpoint {dim sites padded estimates seeds indices range : ℕ} {Image : Type}
    [Nonempty (Fin seeds)] (R : Operations sites padded dim estimates seeds indices range Image)
    (start : Memory dim) {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (tape : Fin T → Fin padded) (j : Fin T) (x : Memory dim)
    (reached : x ∈ (R.kernel.checkpoint start T tape j).support)
    (alive : x.alive = true) (e : Fin estimates)
    (estimated : some e ∈ (Quantum.law R.estimate x.state).support) :
    ∃ out ∈ (SourceCapture.measure (T := T) R start).support,
      out.terminal = some (e,Quantum.posterior R.estimate x.state (some e)) := by
  rw [← logged_checkpoint_map R start [] tape j] at reached
  obtain ⟨entry,live,read⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  let posterior := Quantum.posterior R.estimate x.state (some e)
  have supported : some (e,posterior) ∈ (R.stopEstimate entry.1).support := by
    rw [read,Operations.stopEstimate]
    simp only [alive,Bool.not_true,Bool.false_eq_true,ite_false]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨some e,estimated,rfl⟩
  refine ⟨⟨j,entry.2,some (e,posterior)⟩,?_,rfl⟩
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨j, by simp,?_⟩
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨tape,by simp,?_⟩
  rw [SourceCapture.atStop,OwfCommit.SourceCapture.prefix_eq_checkpoint]
  exact (PMF.mem_support_bind_iff _ _ _).mpr
    ⟨entry,live,(PMF.mem_support_map_iff _ _ _).mpr ⟨some (e,posterior),supported,rfl⟩⟩

private theorem checkpoint_with_heavy {dim sites padded estimates seeds indices range : ℕ}
    {Image : Type} [Nonempty (Fin seeds)] (R : Operations sites padded dim estimates seeds indices range Image)
    (heavy : Fin sites → Fin indices → Finset Image) (start : Memory dim)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    ({R with heavy := heavy}).kernel.checkpoint start T tape j = R.kernel.checkpoint start T tape j := by
  induction T generalizing start with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases rfl (fun k => ?_) j
    simp only [Kernel.checkpoint,Fin.cases_succ]
    change (R.draw start (tape 0)).bind (fun o =>
      ({R with heavy := heavy}).kernel.checkpoint (R.advance start (tape 0) o) T (Fin.tail tape) k) =
      (R.draw start (tape 0)).bind (fun o =>
        R.kernel.checkpoint (R.advance start (tape 0) o) T (Fin.tail tape) k)
    simp only [ih]
end CapturedSupport

section Native

open TreeSourceExtraction HeavySourceInversion
open private OwfCommit.HeavyPairExtraction.bucket from OwfCommit.Recording.HeavySources.PairExtraction

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
private abbrev sitesAt := ProtectedMiss.sitesAt I f n
private abbrev indicesAt := ProtectedMiss.indicesAt n
private abbrev seedsAt (b : ℕ) := 2 ^ fingerprintBits (d n) b
private abbrev SourceTranscript := PublicTranscript (pivots n (d n)) (ThresholdParameters.output n 0)

variable (normal : (A I f).normal n = true) (b : ℕ)
  {W T padded estimates : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

local instance : Nonempty (Fin (seedsAt (d := d) n b)) := ⟨⟨0,by positivity⟩⟩
local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ fingerprintBits (d n) b; positivity⟩⟩

private abbrev Ops := Operations (sitesAt I f n) padded C.memory estimates
  (seedsAt (d := d) n b) (indicesAt n) (2^b) (Bits (d n))
private abbrev Raw := RawSource.Raw T padded estimates (seedsAt (d := d) n b) (indicesAt n) (2^b)

variable (ops : Copy I f n → Transcript → C.Control → Ops I f C n b (padded := padded) (estimates := estimates))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (root : Copy I f n → Transcript → Message → C.Control →
    Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Comp I f n) (i : Copy I f n)

local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f C n normal ops init root component (W := W))
local notation "B₀" => (HeavyCapturedCut.before I f C n normal ops init root component i (W := W))
local notation "jobs₀" => (SelectedSourceIH.jobs I.wire f n normal i)
local notation "phys₀" => (HeavyPairExtraction.protectedOps I f C n normal ops init root component i (W := W))
local notation "fp₀" => (TreeSourceExtraction.fingerprints (d n) b)
local notation "fit₀" => (Iff.mp (ProtocolGrid.normal_iff I.wire f n) normal)

variable {contexts : ℕ} (context : PMF (Fin contexts))
local notation "cut₀" => (OwfCommit.HeavyPairExtraction.bucket (contexts := contexts) I f n normal i)
local notation "G₀" => (TreeSourceExtraction.format cut₀ context (f n) fit₀ fp₀ (Equiv.refl _))
local notation "idx₀" => (Equiv.symm (PermutationDecoder.binary (ThresholdParameters.output n 0)))
local notation "N₀" => (fun θ => TreeSourceExtraction.source (d := d n) cut₀ fit₀ θ)
local notation "ready₀" => (fun θ => SelectedSourceIH.nativeReady I f C n normal ops init root component i
  cut₀ context fp₀ (Equiv.refl _) θ (W := W) rfl rfl rfl)

abbrev program :=
  SelectedSourceIH.program I f C n normal ops init root component i cut₀ context fp₀
    (Equiv.refl _) (W := W) ready₀

local notation "P₀" => (program I f C n normal b ops init root component i context (W := W))
private abbrev ChoiceAt := Choice T (sitesAt I f n) padded

private theorem scheduled (θ : Fin contexts) (site : Fin (sitesAt I f n)) :
    jobs₀[site.val]? = some ((HeavyReportCount.slotJob I f n i normal site).1,N₀ θ) := by
  let s : Slot I f n normal := ⟨i,⟨site.val,by
    rw [show (jobs₀).length = sitesAt I f n from ProtectedMiss.source_count I f n i normal]
    exact site.isLt⟩⟩
  have job : s.job = HeavyReportCount.slotJob I f n i normal site := rfl
  have spec : s.job.2 = N₀ θ := s.source_spec
  rw [job] at spec
  exact (HeavyReportCount.slotJob_at I f n i normal site).trans
    (congrArg some (Prod.ext rfl spec))

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
private theorem split_jobs (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded)) :
    jobs₀ = (jobs₀).take c.site.val ++
      ((HeavyReportCount.slotJob I f n i normal c.site).1,N₀ θ) :: (jobs₀).drop (c.site.val+1) := by
  obtain ⟨within,job⟩ := List.getElem?_eq_some_iff.mp (scheduled I f n normal i θ c.site)
  have split := List.take_append_drop c.site.val (jobs₀)
  rw [List.drop_eq_getElem_cons within,job] at split
  exact split.symm

private abbrev joinedAt (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded)) :
    PMF (Option (SourceTranscript (d := d) n × Row D₀)) :=
  SelectedSourceIH.completed I f C n normal ops init root component i
    ((jobs₀).take c.site.val) ((jobs₀).drop (c.site.val+1)) (N₀ θ) (W := W)

local notation "join₀" => (joinedAt I f C n normal b ops init root component i (W := W))

private theorem joined_row (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded)) :
    ((join₀ θ c).map (Option.map Prod.snd)) = B₀ :=
  SelectedSourceIH.completed_row I f C n normal ops init root component i
    _ _ _ _ (split_jobs I f n normal i θ c)

private theorem joined_ready (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded)) :
    prepareAt P₀ θ c = (join₀ θ c).map (Option.map fun (τ,p) => ⟨θ,τ,ready₀ θ c.site τ p⟩) :=
  SelectedSourceIH.prepareAt_eq I f C n normal ops init root component i
    cut₀ context fp₀ (Equiv.refl _) θ ready₀ c

private theorem joined_wire (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded))
    {τ : SourceTranscript (d := d) n} {p : Row D₀} (seen : some (τ,p) ∈ (join₀ θ c).support) :
    TreeCandidates.nodeWire (SourceCompletion.shape I.wire f n normal i)
      (MaskCandidates.sourceWire I.wire f n normal i p.transcript)
      (HeavyReportCount.slotJob I f n i normal c.site).1 = some (encodeFrom 0 τ) :=
  SelectedSourceIH.completed_wire I f C n normal ops init root component i _ _ _ _
    (split_jobs I f n normal i θ c) seen

private theorem label_of_wire (θ : Fin contexts) (τ : SourceTranscript (d := d) n)
    (z : Fin (indicesAt n)) (y : Bits (d n))
    (opened : SourceHeavy.compatible (n := n) (N₀ θ) (encodeFrom 0 τ) (List.ofFn (idx₀ z)) y) :
    ∃ seed : (G₀).Seed θ, lookupIndex idx₀ τ z = (G₀).label θ seed y := by
  obtain ⟨seed,label⟩ := opened
  let source := N₀ θ
  let nativeSeed : (G₀).Seed θ := seed ∘ Fin.cast (seedWidth_eq cut₀ fit₀ θ)
  have roundtrip : nativeSeed ∘ Fin.cast (seedWidth_eq cut₀ fit₀ θ).symm = seed := by
    funext j
    exact congrArg seed (Fin.ext rfl)
  let paddedY := SourceHiding.paddedValue n (d n) y
  have pad : List.ofFn paddedY = ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) y := by
    exact (List.ofFn_congr (ThresholdParameters.pad_width (Nat.le_max_right n (d n)) y)
      (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) y).get).symm.trans (List.ofFn_get _)
  have h := (NativeTreeProtocol.nodePrimitives (fun _ => []) (fun _ _ => []) (fun _ _ => false)).hash
    source seed paddedY
  change NativeTreeProtocol.nodeHash source.hashWidth (List.ofFn seed) (List.ofFn paddedY) = _ at h
  rw [pad] at h
  have toWire := label_wire cut₀ context (f n) fit₀ fp₀ (Equiv.refl _) θ nativeSeed y
  rw [roundtrip] at toWire
  have native := source.label_wire paddedY seed
  change wireLookup (pivots n (d n)) (ThresholdParameters.output n 0) (encodeFrom 0 τ)
    (List.ofFn (idx₀ z)) =
      some (List.ofFn seed ++ NativeTreeProtocol.nodeHash source.hashWidth (List.ofFn seed)
        (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) y)) at label
  rw [h,← native,← toWire,wireLookup_encode] at label
  exact ⟨nativeSeed,List.ofFn_injective (Option.some.inj label)⟩

/-- A native positive label bucket is included in the matching canonical
CHV bucket for the same protected source transcript. -/
private theorem compatible_of_table
    (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded))
    {τ : SourceTranscript (d := d) n} {p : Row D₀} (seen : some (τ,p) ∈ (join₀ θ c).support)
    (z : Fin (indicesAt n)) (y : Bits (d n))
    (listed : y ∈ (phys₀ p).heavy c.site z) :
    y ∈ (G₀).compatible θ (lookupIndex idx₀ τ z) := by
  have hit := scheduled I f n normal i θ c.site
  have wire := joined_wire I f C n normal b ops init root component i θ c seen
  have decoded : LoggedCandidates.decode (N₀ θ).outputWidth z.val =
      some (List.ofFn (idx₀ z)) := by
    change LoggedCandidates.decode (ThresholdParameters.output n 0) z.val = _
    simpa only [Equiv.apply_symm_apply] using LoggedCandidates.decode_encode (idx₀ z)
  let budget := MaskCandidates.cut I.wire f n normal i (heavySlack n)
  have listed' := listed
  change y ∈ SourceHeavy.table (f n) budget jobs₀
    (TreeCandidates.nodeWire (SourceCompletion.shape I.wire f n normal i)
      (MaskCandidates.sourceWire I.wire f n normal i p.transcript)) c.site z at listed'
  rw [SourceHeavy.table_at _ _ hit wire decoded] at listed'
  obtain ⟨heavy,seed,label⟩ := (SourceHeavy.mem_images ..).mp listed'
  obtain ⟨nativeSeed,eq⟩ := label_of_wire I f n normal b i context θ τ z y ⟨seed,label⟩
  rw [eq]
  refine ((G₀).mem_compatible_label θ nativeSeed y y).mpr ⟨?_,rfl⟩
  change y ∈ Finset.univ.filter ((schedule cut₀ context).heavy (f n) θ)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,heavy⟩

private abbrev selectedOps (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded))
    (τ : SourceTranscript (d := d) n) (p : Row D₀) : Ops I f C n b (padded := padded) (estimates := estimates) :=
  (ready₀ θ c.site τ p).operationsAt c.site idx₀ τ

local notation "selected₀" => (selectedOps I f C n normal b ops init root component i context (W := W))

private theorem selected_flag (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded))
    {τ : SourceTranscript (d := d) n} {p : Row D₀} (seen : some (τ,p) ∈ (join₀ θ c).support)
    (fingerprint : (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (a : Observed (seedsAt (d := d) n b) (indicesAt n) (2^b)) (z₀ : ℕ)
    (mark : (phys₀ p).positiveObserved c.source a = some z₀) :
    (selected₀ θ c τ p).positiveObserved c.source a = some z₀ := by
  rcases a with _ | ⟨g,_ | ⟨z,fp⟩⟩
  · cases mark
  · cases mark
  · simp only [Operations.positiveObserved,c.real,dite_eq_left] at mark ⊢
    change (if fp ∈ ((phys₀ p).heavy c.site z).image ((phys₀ p).fingerprint g) then some z.val else none) =
      some z₀ at mark
    have marked : fp ∈ ((phys₀ p).heavy c.site z).image ((phys₀ p).fingerprint g) := by
      split at mark
      · assumption
      · cases mark
    obtain ⟨y,heavy,rfl⟩ := Finset.mem_image.mp marked
    have compatible := compatible_of_table I f C n normal b ops init root component i context θ c seen z y heavy
    have same : (selected₀ θ c τ p).fingerprint = LoggedFingerprint.fingerprint (d n) b := rfl
    have selected : (selected₀ θ c τ p).heavy c.site z = (G₀).compatible θ (lookupIndex idx₀ τ z) := by
      change (if c.site = c.site then (G₀).compatible θ (lookupIndex idx₀ τ z) else _) = _
      rw [ite_eq_left rfl]
    change (if (phys₀ p).fingerprint g y ∈
        ((selected₀ θ c τ p).heavy c.site z).image ((selected₀ θ c τ p).fingerprint g)
        then some z.val else none) = some z₀
    rw [selected,same,fingerprint,ite_eq_left (Finset.mem_image_of_mem _ compatible)]
    rwa [ite_eq_left marked] at mark

/-- The quantum comparison refers only to reached states and actual
positive-probability coarse measurement and repair outcomes. -/
def ReachedDraws : Prop :=
  ∀ (θ : Fin contexts), θ ∈ context.support →
  ∀ (c : ChoiceAt I f n (T := T) (padded := padded)) (τ : SourceTranscript (d := d) n) (p : Row D₀),
    some (τ,p) ∈ (join₀ θ c).support →
    ∀ j : Fin T, ∀ x ∈ ((phys₀ p).kernel.checkpoint ⟨true,p.state⟩ T c.schedule j).support,
      (selected₀ θ c τ p).draw x (c.schedule j) = (phys₀ p).draw x (c.schedule j) ∧
      ∀ out ∈ ((phys₀ p).draw x (c.schedule j)).support,
        (selected₀ θ c τ p).advance x (c.schedule j) out = (phys₀ p).advance x (c.schedule j) out

local notation "draws₀" => (ReachedDraws I f C n normal b ops init root component i context (W := W))

private theorem bind_atom_mono {X : Type} (μ : PMF X) (a q : X → PMF Bool)
    (small : ∀ x ∈ μ.support, a x true ≤ q x true) :
    (μ.bind a) true ≤ (μ.bind q) true := by
  simp only [PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases h : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (small x h) (by positivity)
  · rw [PMF.mem_support_iff,not_not] at h
    simp [h]

private abbrev physicalScore (c : ChoiceAt I f n (T := T) (padded := padded))
    (entry : Option (Row D₀)) : PMF Bool :=
  match entry with
  | none => PMF.pure false
  | some p => (recordedAt (phys₀ p) ⟨true,p.state⟩ c).map Records.score

local notation "physicalScore₀" => (physicalScore I f C n normal b ops init root component i (W := W))

set_option backward.isDefEq.respectTransparency false in
private theorem physical_choices :
    HeavySourceCost.pairLaw I f C n normal ops init root component i (W := W) =
      (sampleChoice T (sitesAt I f n) padded).bind fun
      | none => PMF.pure false
      | some c => (B₀).bind (physicalScore₀ c) := by
  unfold HeavySourceCost.pairLaw
  have eq (entry : Option (Row D₀)) :
      HeavySourceCost.localPair I f C n normal ops init root component i (W := W) entry =
        (sampleChoice T (sitesAt I f n) padded).bind (fun
          | none => PMF.pure false
          | some c => physicalScore₀ c entry) := by
    cases entry with
    | none =>
      have same : (fun (x : Option (ChoiceAt I f n (T := T) (padded := padded))) =>
          match x with
          | none => PMF.pure false
          | some c => physicalScore₀ c none) = (fun _ => PMF.pure false) := by
        funext x; cases x <;> rfl
      exact ((congrArg (PMF.bind (sampleChoice T (sitesAt I f n) padded)) same).trans (PMF.bind_const _ _)).symm
    | some p =>
      refine (HeavySourceCost.localPair_eq I f C n normal ops init root component i p).trans ?_
      change (phys₀ p).sampledPair ⟨true,p.state⟩ T = _
      rw [sampledPair_choices (T := T) (phys₀ p) ⟨true,p.state⟩]
      apply congrArg (PMF.bind _)
      funext c
      cases c <;> rfl
  rw [funext eq,PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext choice
  cases choice with
  | none => exact PMF.bind_const _ _
  | some c => rfl

/-- The genuine measured source-pair probability lower-bounds the CHV
input pair mass. The only quantum premise is equality on reached draws. -/
theorem avgPair_le
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (draws : draws₀) :
    HeavySourceCost.avgPair I f C n normal ops init root component i (W := W) ≤
      (P₀).pairMass context := by
  unfold HeavySourceCost.avgPair Program.pairMass
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [physical_choices I f C n normal b ops init root component i,
    OwfCommit.HeavyPairExtraction.scored_through_checkpoints P₀ context]
  apply bind_atom_mono
  intro choice _
  rcases choice with _ | c
  · rfl
  · dsimp only
    unfold checkpoints
    rw [PMF.bind_bind,PMF.map_bind]
    let phys := (B₀).bind (physicalScore₀ c)
    have left : phys = context.bind (fun (θ : Fin contexts) =>
        (join₀ θ c).bind (physicalScore₀ c ∘ Option.map Prod.snd)) := by
      symm
      refine Eq.trans ?_ (PMF.bind_const context phys)
      apply congrArg (PMF.bind context)
      funext θ
      rw [← PMF.bind_map,joined_row I f C n normal b ops init root component i θ c]
    change phys true ≤ _
    rw [left]
    apply bind_atom_mono
    intro θ possible
    rw [joined_ready I f C n normal b ops init root component i context θ c,PMF.bind_map,PMF.map_bind]
    apply bind_atom_mono
    intro x seen
    rcases x with _ | ⟨τ,p⟩
    · simp [physicalScore,Records.abort,Records.score,PMF.pure_map]
    · exact recorded_le (phys₀ p) (selected₀ θ c τ p) ⟨true,p.state⟩ c
        (draws θ possible c τ p seen)
        (selected_flag I f C n normal b ops init root component i context θ c seen (fingerprint p))

/-- It suffices that the original accepted coordinates at reached, live
post-estimate states satisfy the selected protected source equation. -/
def ReachedAccepted : Prop :=
  ∀ (θ : Fin contexts), θ ∈ context.support →
  ∀ (c : ChoiceAt I f n (T := T) (padded := padded)) (τ : SourceTranscript (d := d) n) (p : Row D₀),
    some (τ,p) ∈ (join₀ θ c).support →
    ∀ j : Fin T, ∀ x ∈ ((phys₀ p).kernel.checkpoint ⟨true,p.state⟩ T c.schedule j).support,
      x.alive = true → ∀ e, some e ∈ (Quantum.law (phys₀ p).estimate x.state).support →
      ∀ z ∈ (Quantum.basis ((phys₀ p).prepared x.state e)).support,
        (phys₀ p).accepted z = true →
        let index := (phys₀ p).index c.site z
        checkSource G₀ θ idx₀ τ index ((G₀).labelSeed θ (lookupIndex idx₀ τ index))
          ((phys₀ p).image c.site z) = true

local notation "accepted₀" => (ReachedAccepted I f C n normal b ops init root component i context (W := W))

theorem reachedDraws_of_checked
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (accepted : accepted₀) : draws₀ := by
  intro θ possible c τ p joined j x reached
  let R := phys₀ p
  let S := selected₀ θ c τ p
  apply draw_advance_agree R S x (c.schedule j) rfl rfl rfl
  intro live e estimated g z support
  have markEq : S.accepted z = R.accepted z := by
    let index := R.index c.site z
    change (R.accepted z && checkSource G₀ θ idx₀ τ index
      ((G₀).labelSeed θ (lookupIndex idx₀ τ index)) (R.image c.site z)) = R.accepted z
    cases ok : R.accepted z with
    | false => rfl
    | true =>
      have good := accepted θ possible c τ p joined j x reached live e estimated z support ok
      exact Bool.and_eq_true_iff.mpr ⟨rfl,good⟩
  have hashEq : S.fingerprint = R.fingerprint := (fingerprint p).symm
  have indexEq : S.index = R.index := rfl
  have imageEq : S.image = R.image := rfl
  unfold Operations.read
  simp only [markEq,hashEq,indexEq,imageEq]

theorem avgPair_le_of_checked
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (accepted : accepted₀) :
    HeavySourceCost.avgPair I f C n normal ops init root component i (W := W) ≤
      (P₀).pairMass context :=
  avgPair_le I f C n normal b ops init root component i context fingerprint
    (reachedDraws_of_checked I f C n normal b ops init root component i context fingerprint accepted)
/-- A native checked report proves the selected IH acceptance even when
the report uses the sender register before lifting to the common bank. -/
theorem check_of_report {Cread : Circuit}
    (positive : 1 ≤ n) (θ : Fin contexts) (c : ChoiceAt I f n (T := T) (padded := padded))
    {τ : SourceTranscript (d := d) n} {p : Row D₀} (seen : some (τ,p) ∈ (join₀ θ c).support)
    {q : SampledWitness.Report Cread (F.width n)}
    (valid : SampledWitness.Valid I f Cread (ExchangeGrammar.rule I.wire f) n i positive q)
    {t : Transcript} {mask : Message}
    (retained : p.transcript <+: t)
    (atMask : t.length = PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    {z : Fin (indicesAt n)} {y : Bits (d n)}
    (observed : HeavyReportCount.observation I f n i normal (some q) c.site = some (z,y)) :
    checkSource G₀ θ idx₀ τ z ((G₀).labelSeed θ (lookupIndex idx₀ τ z)) y = true := by
  have close := (PMF.mem_support_map_iff _ _ _).mpr
    ⟨some (τ,p),seen,show (Option.map Prod.snd (some (τ,p))) = some p from rfl⟩
  rw [joined_row I f C n normal b ops init root component i θ c] at close
  unfold HeavyCapturedCut.before at close
  obtain ⟨leaf,_,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp close
  open NativeCoverage in
  have atSource : p.transcript.length = SourceCompletion.boundary I.wire f n normal i :=
    (PendingPrefix.supported D₀ (A I f) n (ExchangeGrammar.rule I.wire f)
      (OwfCommit.ParentCountingLaw.choose I f C n normal (physicalOps I f C n ops)
        (rawInit I f n init (sites := sitesAt I f n)) (rawBase I f C n root (sites := sitesAt I f n))
        (W := W) component) (componentActive (A I f) n component)
      (FreshParent.tape I.wire f n normal i leaf (FreshParent.blankParents I.wire f n normal i)) _ live).1
  have unchanged : MaskCandidates.sourceWire I.wire f n normal i t =
      MaskCandidates.sourceWire I.wire f n normal i p.transcript := by
    obtain ⟨trail,rfl⟩ := retained
    exact MaskCandidates.protected_append I.wire f n normal i p.transcript trail atSource.ge
  have scheduled := scheduled I f n normal i θ c.site
  obtain ⟨word,preimage,r,tag,wordEq,ok,hash,wire⟩ :=
    HeavySourceContinuation.tagAt_checked I f (ExchangeGrammar.rule I.wire f) n i normal positive
      valid scheduled atMask extended
  simp only [HeavyReportCount.observation,Option.bind_some,tag,ite_true] at observed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj observed)
  rw [unchanged,joined_wire I f C n normal b ops init root component i θ c seen] at wire
  obtain ⟨readIndex,seed,name,_,verified⟩ := TreeCandidates.record_label ((A I f).primitives n)
    (TreeCandidates.lookup_native I.wire f n normal i) (N₀ θ) r _ ok hash
  let index := PermutationDecoder.binary (ThresholdParameters.output n 0) word
  have source : SourceHeavy.compatible (n := n) (N₀ θ) (encodeFrom 0 τ)
      (List.ofFn (idx₀ index)) (f n preimage) := by
    refine ⟨seed,?_⟩
    rw [show idx₀ index = word from Equiv.symm_apply_apply ..]
    rwa [verifyWireLabel,beq_iff_eq,name,wordEq,← Option.some.inj wire,
      ProtectedMiss.native_hash I f n i normal] at verified
  obtain ⟨seed,eq⟩ := label_of_wire I f n normal b i context θ τ index (f n preimage) source
  change checkSource G₀ θ idx₀ τ index ((G₀).labelSeed θ (lookupIndex idx₀ τ index)) (f n preimage) = true
  unfold checkSource
  rw [eq,Format.labelSeed_label,decide_eq_true_eq]

/-- Transfer acceptance through a law of actual protected report
observations at each estimated checkpoint. The law need not describe
anything about the quantum coherence of the coarse branch. -/
def ReachedReports (Cread : Circuit) (positive : 1 ≤ n) : Prop :=
  ∀ (θ : Fin contexts), θ ∈ context.support →
  ∀ (c : ChoiceAt I f n (T := T) (padded := padded)) (τ : SourceTranscript (d := d) n) (p : Row D₀),
    some (τ,p) ∈ (join₀ θ c).support →
    ∀ j : Fin T, ∀ x ∈ ((phys₀ p).kernel.checkpoint ⟨true,p.state⟩ T c.schedule j).support,
      x.alive = true → ∀ e, some e ∈ (Quantum.law (phys₀ p).estimate x.state).support →
      ∃ μ : PMF (Option (SampledWitness.Report Cread (F.width n))),
        ((Quantum.basis ((phys₀ p).prepared x.state e)).map (fun z =>
          if (phys₀ p).accepted z then some ((phys₀ p).index c.site z,(phys₀ p).image c.site z) else none)) =
          μ.map (fun q => HeavyReportCount.observation I f n i normal q c.site) ∧
        ∀ q, some q ∈ μ.support →
          SampledWitness.Valid I f Cread (ExchangeGrammar.rule I.wire f) n i positive q ∧
          ∃ t mask key, p.transcript <+: t ∧
            t.length = PreKeyExecution.boundary (A I f) n i ∧ (t ++ [(mask,key)]) <+: q.transcript

theorem reachedAccepted_of_reports {Cread : Circuit} (positive : 1 ≤ n)
    (reports : ReachedReports I f C n normal b ops init root component i context (W := W) Cread positive) :
    accepted₀ := by
  intro θ possible c τ p joined j x reached alive e estimated z live ok
  obtain ⟨μ,law,checked⟩ := reports θ possible c τ p joined j x reached alive e estimated
  have observed : some ((phys₀ p).index c.site z,(phys₀ p).image c.site z) ∈
      ((Quantum.basis ((phys₀ p).prepared x.state e)).map (fun k =>
        if (phys₀ p).accepted k then some ((phys₀ p).index c.site k,(phys₀ p).image c.site k)
        else none)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨z,live,ite_eq_left ok⟩
  rw [law] at observed
  obtain ⟨q,seen,matching⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  cases q with
  | none => cases matching
  | some q =>
    obtain ⟨valid,t,mask,key,retained,atMask,extended⟩ := checked q seen
    exact check_of_report I f C n normal b ops init root component i context positive θ c joined valid
      retained atMask ⟨key,extended⟩ matching
theorem avgPair_le_of_reports {Cread : Circuit} (positive : 1 ≤ n)
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (reports : ReachedReports I f C n normal b ops init root component i context (W := W) Cread positive) :
    HeavySourceCost.avgPair I f C n normal ops init root component i (W := W) ≤
      (P₀).pairMass context :=
  avgPair_le_of_checked I f C n normal b ops init root component i context fingerprint
    (reachedAccepted_of_reports I f C n normal b ops init root component i context positive reports)
variable (endpoints : TreeSourceExtraction.Readout
  (OwfCommit.HeavyPairExtraction.bucket (contexts := contexts) I f n normal i) context (f n)
  (TreeSourceExtraction.fingerprints (d n) b))
private abbrev decoded := TreeSourceExtraction.family cut₀ context (f n) fp₀ endpoints

/-- External CHV on the native selected-source sender yields the OWF
inversion lower bound at the weight of the physical pair. -/
theorem inversion_lower
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (draws : draws₀) (constant : ℕ+) (ε : ℝ) (positive : 0 < ε)
    (reached : ε ≤ HeavySourceCost.avgPair I f C n normal ops init root component i (W := W))
    (chv : (P₀).CHV context (decoded I f n normal b i context endpoints).terminal constant)
    (run : InverterLaw d)
    (implemented : run n = (decoded I f n normal b i context endpoints).transfer.inverterLaw) :
    ε^2 / ((constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 *
        (labelWidth n (d n) : ℝ)^2 * bucketBound n) - 1/((2^b : ℕ) : ℝ) ≤
      (inversionProbability f run n).toReal := by
  let S := decoded I f n normal b i context endpoints
  let loss := (constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 * (labelWidth n (d n) : ℝ)^2
  have pair : ε ≤ (P₀).pairMass context :=
    reached.trans (avgPair_le I f C n normal b ops init root component i context fingerprint draws)
  have original : ε^2/loss ≤ S.terminal.originalMass := chv.bound ε positive pair
  have heavy : ε^2/loss - bucketBound n/((2^b : ℕ) : ℝ) ≤ S.terminal.heavyMass := by
    linarith only [original, S.terminal.originalMass_le_witnessMass, S.terminal.witnessMass_eq,
      S.light_eq_fingerprint, S.fingerprintBudget.bound]
  have bucket_pos : 0 < bucketBound n := by unfold bucketBound; positivity
  have game := S.transfer.challengeSuccess_eq_inversionProbability run implemented
  have final := (div_le_div_of_nonneg_right (heavy.trans S.heavy_le_transfer) bucket_pos.le).trans
    ((S.transfer.change_of_measure bucket_pos).trans_eq game)
  have cancel : bucketBound n/((2^b : ℕ) : ℝ)/bucketBound n = 1/((2^b : ℕ) : ℝ) := by
    rw [div_div,mul_comm (((2^b : ℕ) : ℝ)),← div_div,div_self bucket_pos.ne']
  rw [sub_div,cancel,div_div] at final
  exact final
/-- External CHV on the native selected-source sender yields the OWF
inversion lower bound at the weight of the physical pair. -/
theorem inversion_lower_of_checked
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (accepted : accepted₀) (constant : ℕ+) (ε : ℝ) (positive : 0 < ε)
    (reached : ε ≤ HeavySourceCost.avgPair I f C n normal ops init root component i (W := W))
    (chv : (P₀).CHV context (decoded I f n normal b i context endpoints).terminal constant)
    (run : InverterLaw d)
    (implemented : run n = (decoded I f n normal b i context endpoints).transfer.inverterLaw) :
    ε^2 / ((constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 *
        (labelWidth n (d n) : ℝ)^2 * bucketBound n) - 1/((2^b : ℕ) : ℝ) ≤
      (inversionProbability f run n).toReal :=
  inversion_lower I f C n normal b ops init root component i context endpoints fingerprint
    (reachedDraws_of_checked I f C n normal b ops init root component i context fingerprint accepted)
    constant ε positive reached chv run implemented

theorem inversion_lower_of_reports {Cread : Circuit} (validLength : 1 ≤ n)
    (fingerprint : ∀ p, (phys₀ p).fingerprint = LoggedFingerprint.fingerprint (d n) b)
    (reports : ReachedReports I f C n normal b ops init root component i context (W := W) Cread validLength) (constant : ℕ+) (ε : ℝ) (positive : 0 < ε)
    (reached : ε ≤ HeavySourceCost.avgPair I f C n normal ops init root component i (W := W))
    (chv : (P₀).CHV context (decoded I f n normal b i context endpoints).terminal constant)
    (run : InverterLaw d)
    (implemented : run n = (decoded I f n normal b i context endpoints).transfer.inverterLaw) :
    ε^2 / ((constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 *
        (labelWidth n (d n) : ℝ)^2 * bucketBound n) - 1/((2^b : ℕ) : ℝ) ≤
      (inversionProbability f run n).toReal :=
  inversion_lower_of_checked I f C n normal b ops init root component i context endpoints fingerprint
    (reachedAccepted_of_reports I f C n normal b ops init root component i context validLength reports)
    constant ε positive reached chv run implemented

end Native

section Workspace

open HeavyHistoryWorkspace RetainedWorkspace
open private OwfCommit.HeavyCutLaw.recording from OwfCommit.Recording.HeavySources.CutLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true)
  {W nativeCalls nativeSites nativePad nativeEst nativeSeeds nativeIx nativeRange : ℕ}
  [Nonempty (Fin nativeCalls)] [Nonempty (Fin nativePad)] [Nonempty (Fin nativeSeeds)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev NativeRaw := RawSource.Raw nativeCalls nativePad nativeEst nativeSeeds nativeIx nativeRange
variable (orig : Copy I f n → Transcript → C.Control →
    Operations nativeSites nativePad C.memory nativeEst nativeSeeds nativeIx nativeRange (Bits (d n)))
  (init : Copy I f n → NativeRaw (nativeCalls := nativeCalls) (nativePad := nativePad) (nativeEst := nativeEst)
    (nativeSeeds := nativeSeeds) (nativeIx := nativeIx) (nativeRange := nativeRange))
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)
  (J : Instrument (HeavyFreshTrial.Opened I f n) C.memory)
  (b slots ref : ℕ) [NeZero slots] {T padded estimates : ℕ}
  [Nonempty (Fin T)] [Nonempty (Fin padded)]

local instance : Nonempty (Fin (seedsAt (d := d) n b)) := ⟨⟨0,by positivity⟩⟩

variable (single : Operations (sitesAt I f n) padded (C.memory * InstrumentDilation.workspace J)
    estimates (seedsAt (d := d) n b) (indicesAt n) (2^b) (Bits (d n)))
  (estimate : Instrument (Option (Fin estimates)) C.memory)
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (blank : Fin C.memory) (i : Copy I f n) (t : Transcript) (ctrl : C.Control)

local notation "native₀" => (fun i t m c (_ : NativeRaw (nativeCalls := nativeCalls) (nativePad := nativePad)
    (nativeEst := nativeEst) (nativeSeeds := nativeSeeds) (nativeIx := nativeIx) (nativeRange := nativeRange)) =>
      factory i t m c)
local notation "D₁" => (OwfCommit.HeavyCutLaw.recording I f C n normal orig init native₀ (W := W))
local notation "R₁" => (cyclic J slots ref (HeavyClockedOpening.nativeReadout I f C n J b single) estimate)

/-- At each real stopped coordinate of the retained bank, use the native
reflected-report law on the sender marginal. All checked reports keep
the original pre-source transcript. -/
theorem workspace_reports (used : ℕ) (start : Memory (dim J slots ref))
    (fits : used+T ≤ slots) (ready : BlankWindow J slots ref used start)
    (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (HeavyPreparation.instrument I f C n normal factory positive L negate blank W i t ctrl) σ)
    (clocked : t.length = FreshParent.sourceCut I.wire f n normal i)
    (c : Comp I f n) (saved : (D₁ c).Memory) (site : Fin (sitesAt I f n))
    (tape : Fin T → Fin padded) (j : Fin T) (x : Memory (dim J slots ref))
    (reached : x ∈ ((R₁).kernel.checkpoint start T tape j).support)
    (alive : x.alive = true) (e : Fin estimates)
    (estimated : some e ∈ (Quantum.law (R₁).estimate x.state).support) :
    ∃ μ : PMF (Option (SampledWitness.Report C (F.width n))),
      ((Quantum.basis ((R₁).prepared x.state e)).map (fun z =>
        if (R₁).accepted z then some ((R₁).index site z,(R₁).image site z) else none)) =
        μ.map (fun q => HeavyReportCount.observation I f n i normal q site) ∧
      ∀ q, some q ∈ μ.support →
        SampledWitness.Valid I f C (ExchangeGrammar.rule I.wire f) n i positive q ∧
        ∃ t' mask key, t <+: t' ∧ t'.length = PreKeyExecution.boundary (A I f) n i ∧
          (t' ++ [(mask,key)]) <+: q.transcript := by
  obtain ⟨out,seen,terminal⟩ := capture_of_checkpoint (R₁) start tape j x reached alive e estimated
  let ρ := Quantum.posterior (R₁).estimate x.state (some e)
  let p := HeavyRetainedTrial.row I f C n normal factory W t ctrl J orig init slots ref c saved ρ
  let μ := HeavyCutLaw.finish I f C n normal orig init native₀ positive L negate c i (some p) (W := W)
  have law := HeavyClockedOpening.stopped_observation_window I f C n normal orig init positive L negate
    J b slots ref single estimate factory blank i t ctrl used start fits ready out seen compiled clocked c saved site
  rw [terminal] at law
  refine ⟨μ,law,?_⟩
  intro q live
  obtain ⟨valid,t',mask,key,preserved,atMask,extended⟩ :=
    HeavyClockedOpening.finish_report I f C n normal orig init native₀ positive L negate c i
      (p := p) clocked live
  exact ⟨valid,t',mask,key,preserved,atMask,extended⟩

end Workspace

section Shared

open HeavyHistoryWorkspace RetainedWorkspace NativeCoverage
open private OwfCommit.HeavyPairExtraction.bucket from OwfCommit.Recording.HeavySources.PairExtraction
open private OwfCommit.HeavyCutLaw.recording from OwfCommit.Recording.HeavySources.CutLaw

private theorem lifted_tree (C : Circuit) {w : ℕ}
    (memory : HeavyWorkspaceSender.Layout C.memory w)
    (opening : HeavyWorkspaceSender.Layout C.output w) (blank : Fin w)
    (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule) (j : ℕ) :
    HeavyPrefixWorkspace.tree (HeavyWorkspaceSender.circuit C memory opening blank) A n R j =
      HeavyPrefixWorkspace.tree C A n R j := by
  unfold HeavyPrefixWorkspace.tree
  apply congrArg (Finset.biUnion Finset.univ)
  funext tape
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [HeavyPrefixWorkspace.fixed,HeavyPrefixWorkspace.fixed,ih]
    apply congrArg (Finset.biUnion (HeavyPrefixWorkspace.fixed C A n R tape j))
    funext p
    change Transcript × C.Control at p
    simp only [HeavyPrefixWorkspace.successors,HeavyWorkspaceSender.circuit,HeavyWorkspaceSender.action]
    ext z : 1
    change Transcript × C.Control at z
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨o,_,found⟩ := Finset.mem_biUnion.mp h
      refine ⟨o,?_⟩
      rcases read : (C.send j p.1 p.2).report o with _ | ⟨m,c⟩
      · simp only [read] at found ⊢
        exact found
      · by_cases good : R.valid n (p.1 ++ [(m,wire A n R tape p.1 m)]) = true
        · simp only [read,ite_eq_left good] at found ⊢
          exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp found)
        · simp only [read,ite_eq_right good] at found ⊢
          exact found
    · rintro ⟨o,found⟩
      refine Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,?_⟩
      rcases read : (C.send j p.1 p.2).report o with _ | ⟨m,c⟩
      · simp only [read] at found ⊢
        exact found
      · by_cases good : R.valid n (p.1 ++ [(m,wire A n R tape p.1 m)]) = true
        · simp only [read,ite_eq_left good] at found ⊢
          exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp found)
        · simp only [read,ite_eq_right good] at found ⊢
          exact found

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W] (ref : ℕ) (reference : Fin ref)
  (b : ℕ) {T padded estimates : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]

local instance : Nonempty (Fin (seedsAt (d := d) n b)) := ⟨⟨0,by positivity⟩⟩
local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (d n) b; positivity⟩⟩

local notation "capacity₊" => (HeavyBankSize.capacity I f n T)
local notation "family₊" => (HeavySharedRecorder.family I f C n normal factory positive L negate blank W)
local notation "anchor₊" => (HeavyCommonWorkspace.atPrefix family₊ none)
local notation "C₊" => (HeavySharedRecorder.circuit I f C n normal factory positive L negate blank W
  capacity₊ ref reference)
local notation "J₊" => (HeavySharedRecorder.instrument I f C n normal factory positive L negate blank W)

variable (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : Copy I f n → Transcript → C.Control →
    HeavyCyclicOperations.Repair (d := d) n b (estimates := estimates) (padded := padded)
      (C.memory * InstrumentDilation.workspace
        (HeavyCommonWorkspace.atPrefix
          (HeavySharedRecorder.family I f C n normal factory positive L negate blank W) none)))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (root : Copy I f n → Transcript → Message → C.Control →
    Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Comp I f n) (i : Copy I f n) {contexts : ℕ} (context : PMF (Fin contexts))
  (orig : Copy I f n → Transcript → C.Control → Ops I f C n b (padded := padded) (estimates := estimates))

local notation "ops₊" => (HeavyCyclicOperations.operations I f C n normal factory positive L negate blank W
  b capacity₊ ref reference estimate repair)
local notation "root₊" => (HeavyReachableWindow.rootFamily I f C n normal factory positive L negate blank W
  b capacity₊ ref root)
local notation "D₊" => (OwfCommit.HeavyCapturedCut.recording I f C₊ n normal ops₊ init root₊ component (W := W))
local notation "before₊" => (HeavyCapturedCut.before I f C₊ n normal ops₊ init root₊ component i (W := W))
local notation "native₀" => (fun i t m c (_ : Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates)) =>
  factory i t m c)
local notation "D₁" => (OwfCommit.HeavyCutLaw.recording I f C n normal orig init native₀ component (W := W))

include orig

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1800 in
/-- Every actual estimated coordinate in the allocated shared bank has
the selected checked report law. The guard and lifted root cycles give
the window invariant at the actual native prefix. -/
theorem shared_reports :
    ReachedReports I f C₊ n normal b ops₊ init root₊ component i context (W := W) C positive := by
  intro θ _ c τ p seen j x reached alive e stopped
  have before : some p ∈ (before₊).support := by
    rw [← joined_row I f C₊ n normal b ops₊ init root₊ component i θ c]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨some (τ,p),seen,rfl⟩
  have window := HeavyReachableWindow.before_window I f C n normal factory positive L negate
    blank W b capacity₊ ref reference estimate repair init root component i before
  have fits := HeavyBankSize.fits I f n T normal i
  have treeMem := HeavyPrefixWorkspace.before_mem I f C₊ n normal ops₊ init root₊ component i p before
  have treeEq : HeavyPrefixWorkspace.tree C₊ (A I f) n (ExchangeGrammar.rule I.wire f)
      (FreshParent.sourceCut I.wire f n normal i) =
      HeavyPrefixWorkspace.tree C (A I f) n (ExchangeGrammar.rule I.wire f)
        (FreshParent.sourceCut I.wire f n normal i) :=
    lifted_tree C (HeavyWorkspaceSender.retainedLayout anchor₊ capacity₊ ref)
      (HeavyWorkspaceSender.Layout.product C.output
        (HeavyWorkspaceSender.retainedCount anchor₊ capacity₊ ref))
      (HeavyWorkspaceSender.retainedBlank anchor₊ capacity₊ ref reference)
      (A I f) n (ExchangeGrammar.rule I.wire f) _
  rw [treeEq] at treeMem
  have compiled := HeavySharedRecorder.supported_law I f C n normal factory positive L negate blank W
    i p.transcript p.control treeMem
  have clocked : p.transcript.length = FreshParent.sourceCut I.wire f n normal i := by
    unfold HeavyCapturedCut.before at before
    obtain ⟨leaf,_,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp before
    exact (PendingPrefix.supported D₊ (A I f) n (ExchangeGrammar.rule I.wire f)
      (OwfCommit.ParentCountingLaw.choose I f C₊ n normal (physicalOps I f C₊ n ops₊)
        (rawInit I f n init (sites := sitesAt I f n)) (rawBase I f C₊ n root₊ (sites := sitesAt I f n))
        (W := W) component) (componentActive (A I f) n component)
      (FreshParent.tape I.wire f n normal i leaf (FreshParent.blankParents I.wire f n normal i)) _ live).1
  let R := ops₊ i p.transcript p.control
  let heavy := MaskCandidates.heavyTable (sites := sitesAt I f n) (indices := indicesAt n)
    I.wire f n normal i (TreeSourceExtraction.heavySlack n) p.transcript
  change x ∈ (({R with heavy := heavy}).kernel.checkpoint ⟨true,p.state⟩ T c.schedule j).support at reached
  rw [checkpoint_with_heavy] at reached
  let J := J₊ i p.transcript p.control
  let single := HeavyCyclicOperations.single I f C n b J (repair i p.transcript p.control)
  let est := estimate i p.transcript p.control
  let R' := cyclic J capacity₊ ref (HeavyClockedOpening.nativeReadout I f C n J b single) est
  have same : R' = R := rfl
  have step : x ∈ (R'.kernel.checkpoint ⟨true,p.state⟩ T c.schedule j).support := by
    rw [same]
    exact reached
  have estimateSeen : some e ∈ (Quantum.law R'.estimate x.state).support := by
    rw [same]
    exact stopped
  have reports := workspace_reports I f C n normal orig init positive L negate J b capacity₊ ref
    single est factory blank i p.transcript p.control _ ⟨true,p.state⟩ fits window compiled clocked component
    (first D₁).memory c.site c.schedule j x step alive e estimateSeen
  change (∃ μ : PMF (Option (SampledWitness.Report C (F.width n))),
    ((Quantum.basis (R'.prepared x.state e)).map (fun z =>
      if R'.accepted z then some (R'.index c.site z,R'.image c.site z) else none)) =
      μ.map (fun q => HeavyReportCount.observation I f n i normal q c.site) ∧ _) at reports
  rw [same] at reports
  exact reports

theorem shared_avgPair_le :
    HeavySourceCost.avgPair I f C₊ n normal ops₊ init root₊ component i (W := W) ≤
      (program I f C₊ n normal b ops₊ init root₊ component i context (W := W)).pairMass context :=
  avgPair_le_of_reports I f C₊ n normal b ops₊ init root₊ component i context positive (fun _ => rfl)
    (shared_reports I f C n normal factory positive L negate blank W ref reference b estimate repair
      init root component i context orig)

variable (endpoints : TreeSourceExtraction.Readout
  (OwfCommit.HeavyPairExtraction.bucket (contexts := contexts) I f n normal i) context (f n)
  (TreeSourceExtraction.fingerprints (d n) b))

local notation "terminal₊" => (decoded I f n normal b i context endpoints)

/-- The native physical shared-bank experiment supplies the actual pair
mass required by the external CHV extraction theorem. -/
theorem shared_inversion_lower (constant : ℕ+) (ε : ℝ) (eps_pos : 0 < ε)
    (reached : ε ≤ HeavySourceCost.avgPair I f C₊ n normal ops₊ init root₊ component i (W := W))
    (chv : (program I f C₊ n normal b ops₊ init root₊ component i context (W := W)).CHV
      context (terminal₊).terminal constant)
    (run : InverterLaw d) (implemented : run n = (terminal₊).transfer.inverterLaw) :
    ε^2 / ((constant : ℝ) * (2 : ℝ)^ThresholdParameters.output n 0 *
        (TreeSourceExtraction.labelWidth n (d n) : ℝ)^2 * TreeSourceExtraction.bucketBound n) -
        1/((2^b : ℕ) : ℝ) ≤ (inversionProbability f run n).toReal :=
  inversion_lower_of_reports I f C₊ n normal b ops₊ init root₊ component i context endpoints positive (fun _ => rfl)
    (shared_reports I f C n normal factory positive L negate blank W ref reference b estimate repair
      init root component i context orig)
    constant ε eps_pos reached chv run implemented

end Shared

end
end OwfCommit.SelectedPairCoupling
