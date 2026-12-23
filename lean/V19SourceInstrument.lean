import V19OrderedRecorder
import V19SourceCapture

/-! Realize the stopped source recorder by a finite instrument and pass
its classical records and conditional state to the ordered recorder. -/
namespace OwfCommit.V19SourceInstrument

open ClassicalInteraction InstrumentComposition Matrix ProverInstruments RecorderInstrument
open RecorderMarginals SourceRootReadout SourceStopExecution SourceStopExecution.Recorder
open V19RecorderInstrument
open scoped Classical ENNReal ComplexOrder

noncomputable section

section MeasurementLaws

variable {A B : Type} [Fintype A] [Fintype B] {d : ℕ}

private theorem density_injective : Function.Injective (State.density (d := d)) := by
  rintro ⟨ρ,hρ,tρ⟩ ⟨σ,hσ,tσ⟩ same
  change ρ = σ at same
  cases same
  rfl

private theorem unitReference_injective : Function.Injective (unitReference (d := d)) := by
  intro ρ σ h
  ext i j : 1
  exact congrFun (congrFun h (i, (0 : Fin 1))) (j, (0 : Fin 1))

private theorem branchOperator_smul (I : Instrument A d) (a : A) (w : ℝ) (ρ : Operator d) :
    branchOperator I a (w • ρ) = w • branchOperator I a ρ := by
  simp only [branchOperator, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem posterior_branchOperator (I : Instrument A d) (ρ : State d) (a : A) :
    (Quantum.law I ρ a).toReal • (Quantum.posterior I ρ a).density =
      branchOperator I a ρ.density :=
  Quantum.posterior_weight I ρ a

private theorem measured_eq_map_of_weighted (I : Instrument A d) (ρ : State d)
    (μ : PMF A) (next : A → State d)
    (h : ∀ a, (μ a).toReal • (next a).density = branchOperator I a ρ.density) :
    measured I ρ = μ.map fun a => (a, next a) := by
  have weight (a : A) :
      (Quantum.law I ρ a).toReal = (μ a).toReal := by
    have eq := congrArg (fun M : Operator d => M.trace.re)
      ((Quantum.posterior_weight I ρ a).trans (h a).symm)
    simpa [Matrix.trace_smul, (Quantum.posterior I ρ a).normalized, (next a).normalized,
      Complex.real_smul] using eq
  have law : Quantum.law I ρ = μ := by
    ext a
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (weight a)
  ext row
  simp only [measured, law, PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases hz : μ a = 0
  · simp [hz]
  · have hn : (μ a).toReal ≠ 0 := (ENNReal.toReal_pos hz (μ.apply_ne_top a)).ne'
    have hs : Quantum.posterior I ρ a = next a := by
      apply density_injective
      have eq := (Quantum.posterior_weight I ρ a).trans (h a).symm
      rw [law] at eq
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
        congrArg (fun M : Operator d => (μ a).toReal⁻¹ • M) eq
    rw [hs]

omit [Fintype A] [Fintype B] in
private theorem map_apply_injective (μ : PMF A) (f : A → B)
    (inj : Function.Injective f) (a : A) : μ.map f (f a) = μ a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' h
    have different : f a ≠ f a' := fun eq => h (inj eq).symm
    simp [different]

theorem readout_embedding_branch (I : Instrument A d) (f : A → B) (inj : Function.Injective f)
    {r : ℕ} (ρ : JointOperator d r) (a : A) :
    (readout I f).branch (f a) ρ = I.branch a ρ := by
  rw [readout_branch, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro a' _ h
    have different : f a' ≠ f a := fun eq => h (inj eq)
    simp [different]

/-- An injective classical relabeling preserves the measured conditional state. -/
theorem measured_readout_of_injective (I : Instrument A d) (f : A → B)
    (inj : Function.Injective f) (ρ : State d) :
    measured (readout I f) ρ =
      (measured I ρ).map fun p => (f p.1, p.2) := by
  let next (b : B) : State d :=
    if h : ∃ a, f a = b then Quantum.posterior I ρ h.choose else ρ
  have decode (a : A) : next (f a) = Quantum.posterior I ρ a := by
    unfold next
    split
    · rename_i h
      rw [inj h.choose_spec]
    · rename_i h
      exact (h ⟨a,rfl⟩).elim
  have weighted (b : B) :
      (((Quantum.law I ρ).map f) b).toReal • (next b).density =
        branchOperator (readout I f) b ρ.density := by
    by_cases existsPreimage : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := existsPreimage
      rw [map_apply_injective _ _ inj, decode, posterior_branchOperator]
      apply unitReference_injective
      rw [← unitReference_branch, ← unitReference_branch, readout_embedding_branch _ _ inj]
    · have none (a : A) : f a ≠ b := fun eq => existsPreimage ⟨a, eq⟩
      have zero : ((Quantum.law I ρ).map f) b = 0 := by
        rw [PMF.map_apply]
        simp [fun a => Ne.symm (none a)]
      rw [zero, ENNReal.toReal_zero, zero_smul]
      apply unitReference_injective
      rw [← unitReference_branch, readout_branch]
      simp [none, unitReference]
  rw [measured_eq_map_of_weighted _ _ _ _ weighted,
    PMF.map_comp, measured, PMF.map_comp]
  congr 1
  funext a
  simp only [Function.comp_apply, decode]

/-- Compose instruments while retaining both classical labels. -/
def keepThen (I : Instrument A d) (J : A → Instrument B d) : Instrument (A × B) d :=
  thenBranch I (fun a => readout (J a) (a, ·))

theorem keepThen_branch (I : Instrument A d) (J : A → Instrument B d) {r : ℕ}
    (ρ : JointOperator d r) (a : A) (b : B) :
    (keepThen I J).branch (a,b) ρ = (J a).branch b (I.branch a ρ) := by
  rw [keepThen, thenBranch_branch, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · exact readout_embedding_branch _ _ (fun _ _ eq => (Prod.mk.inj eq).2) _ _
  · intro a' _ ne
    rw [readout_branch]
    apply Finset.sum_eq_zero
    intro b' _
    simp [ne]

private theorem keepThen_branchOperator (I : Instrument A d) (J : A → Instrument B d)
    (ρ : Operator d) (a : A) (b : B) :
    branchOperator (keepThen I J) (a,b) ρ = branchOperator (J a) b (branchOperator I a ρ) := by
  apply unitReference_injective
  rw [← unitReference_branch (keepThen I J), ← unitReference_branch (J a),
    ← unitReference_branch I, keepThen_branch]

/-- Measuring a kept-label composite is the sequential measured process,
including its joint pair of labels and the exact final posterior. -/
theorem measured_keepThen (I : Instrument A d) (J : A → Instrument B d) (ρ : State d) :
    measured (keepThen I J) ρ =
      (measured I ρ).bind fun p => (measured (J p.1) p.2).map fun q => ((p.1,q.1),q.2) := by
  let σ (a : A) := Quantum.posterior I ρ a
  let μ := (Quantum.law I ρ).bind fun a => (Quantum.law (J a) (σ a)).map (a, ·)
  have weight (a : A) (b : B) :
      μ (a,b) = Quantum.law I ρ a * Quantum.law (J a) (σ a) b := by
    change ((Quantum.law I ρ).bind fun a' => (Quantum.law (J a') (σ a')).map (a', ·)) (a,b) = _
    rw [PMF.bind_apply, tsum_eq_single a]
    · rw [map_apply_injective _ _ (fun _ _ eq => (Prod.mk.inj eq).2)]
    · intro a' different
      rw [PMF.map_apply]
      simp [Ne.symm different]
  have branchWeight (z : A × B) :
      (μ z).toReal • (Quantum.posterior (J z.1) (σ z.1) z.2).density =
        branchOperator (keepThen I J) z ρ.density := by
    obtain ⟨a,b⟩ := z
    rw [keepThen_branchOperator, weight, ENNReal.toReal_mul, mul_smul, posterior_branchOperator,
      ← branchOperator_smul, show σ a = Quantum.posterior I ρ a from rfl,
      posterior_branchOperator]
  rw [measured_eq_map_of_weighted _ _ _ _ branchWeight]
  simp only [μ, σ, measured, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- Drawing a finite classical coin leaves the input quantum state intact. -/
theorem measured_sample (μ : PMF A) (ρ : State d) :
    measured (sample μ d) ρ = μ.map (·, ρ) := by
  apply measured_eq_map_of_weighted
  intro a
  apply unitReference_injective
  rw [← unitReference_branch, sample_branch]
  rfl

/-- A deterministic unitary gate applies the corresponding normalized rotation. -/
theorem measured_applyGate (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : State d) :
    measured (applyGate U) ρ = PMF.pure ((), Quantum.rotate U ρ) := by
  have h (a : Unit) : ((PMF.pure ()) a).toReal • (Quantum.rotate U ρ).density =
      branchOperator (applyGate U) a ρ.density := by
    cases a
    rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_smul]
    change _ = ∑ _ : Fin 1, (U : Operator d) * ρ.density * (U : Operator d)ᴴ
    rw [Fintype.sum_unique]
    rfl
  rw [measured_eq_map_of_weighted _ _ _ _ h, PMF.pure_map]

/-- Reversing the unitary rotates by its adjoint on the same workspace. -/
theorem measured_reverseGate (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : State d) :
    measured (reverseGate U) ρ = PMF.pure ((), Quantum.rotate (star U) ρ) := by
  have h (a : Unit) : ((PMF.pure ()) a).toReal • (Quantum.rotate (star U) ρ).density =
      branchOperator (reverseGate U) a ρ.density := by
    cases a
    rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_smul]
    change _ = ∑ _ : Fin 1, (U : Operator d)ᴴ * ρ.density * ((U : Operator d)ᴴ)ᴴ
    rw [Fintype.sum_unique]
    rfl
  rw [measured_eq_map_of_weighted _ _ _ _ h, PMF.pure_map]

end MeasurementLaws

abbrev CycleSuffix (seeds indices fingerprints : ℕ) :=
  Fin seeds × Record indices fingerprints × Bool

abbrev CycleLabel (estimates seeds indices fingerprints : ℕ) :=
  Option (Fin estimates) × Option (CycleSuffix seeds indices fingerprints)

abbrev History (T padded estimates seeds indices fingerprints : ℕ) :=
  Fin T → Option (Fin padded × CycleLabel estimates seeds indices fingerprints)

abbrev Label (T padded estimates seeds indices fingerprints : ℕ) :=
  Fin T × (Fin T → Fin padded) ×
    History T padded estimates seeds indices fingerprints × Option (Fin estimates)

variable {sites padded d estimates seeds indices fingerprints T : ℕ} {Image : Type}
variable (R : Operations sites padded d estimates seeds indices fingerprints Image)

local notation "Raw" => Outcome estimates seeds indices fingerprints
local notation "Cycle" => CycleLabel estimates seeds indices fingerprints
local notation "Suffix" => CycleSuffix seeds indices fingerprints
local notation "Code" => Label T padded estimates seeds indices fingerprints
local notation "Log" => V19SourceCapture.Records padded estimates seeds indices fingerprints
local notation "Result" => V19SourceCapture.Capture T padded d estimates seeds indices fingerprints

private def raw : Cycle → Raw
  | (some e, some (g,z,ok)) => some (e,g,z,ok)
  | _ => none

/-- Replay the used slots in chronological order; blank slots carry no record. -/
def records (h : History T padded estimates seeds indices fingerprints) : Log :=
  (List.ofFn h).filterMap (Option.map fun p => (p.1, raw p.2))

private theorem records_cons (head : Fin padded × Cycle)
    (tail : History T padded estimates seeds indices fingerprints) :
    records (Fin.cons (some head) tail) = (head.1, raw head.2) :: records tail := by
  simp [records, List.ofFn_succ]

private theorem records_empty : records (fun _ : Fin T => (none : Option (Fin padded × Cycle))) = [] := by
  induction T with
  | zero => simp [records]
  | succ T ih => simpa only [records, List.ofFn_succ, List.filterMap_cons, Option.map_none, Fin.tail_def] using ih

private def continues (o : Raw) : Bool := o.any (fun p => p.2.2.2)

private theorem advance_alive (s : Memory d) (c : Fin padded) (o : Raw) :
    (R.advance s c o).alive = continues o := by
  cases o <;> rfl

private def prepend (c : Fin padded)
    (p : Cycle × (History T padded estimates seeds indices fingerprints × Option (Fin estimates))) :
    History (T+1) padded estimates seeds indices fingerprints × Option (Fin estimates) :=
  (Fin.cons (some (c,p.1)) p.2.1,p.2.2)

private theorem prepend_injective (c : Fin padded) :
    Function.Injective (prepend (T := T) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) c) := by
  rintro ⟨x,h,e⟩ ⟨x',h',e'⟩ eq
  apply Prod.ext
  · have first := congrArg (fun p => p.1 0) eq
    simpa only [prepend, Fin.cons_zero, Option.some.injEq, Prod.mk.injEq, true_and] using first
  · apply Prod.ext
    · funext k
      have later := congrArg (fun p => p.1 k.succ) eq
      simpa only [prepend, Fin.cons_succ] using later
    · have last := congrArg (fun p => p.2) eq
      exact last

private def terminal (alive : Bool) : Instrument (Option (Fin estimates)) d :=
  if alive then R.estimate else sample (PMF.pure none) d

private def blank (e : Option (Fin estimates)) :
    History T padded estimates seeds indices fingerprints × Option (Fin estimates) :=
  (fun _ => none,e)

private theorem blank_injective : Function.Injective
    (blank (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints)) := by
  intro e f eq
  have h := congrArg (fun p => p.2) eq
  exact h

variable [Nonempty (Fin seeds)]

private def gateBefore {Y : Type} [Fintype Y] (U : Instrument Unit d) (J : Instrument Y d) :
    Instrument Y d := readout (keepThen U (fun _ => J)) Prod.snd

private theorem measured_gateBefore {Y : Type} [Fintype Y] (U : Instrument Unit d)
    (J : Instrument Y d) (ρ σ : State d) (h : measured U ρ = PMF.pure ((),σ)) :
    measured (gateBefore U J) ρ = measured J σ := by
  rw [gateBefore, measured_readout_of_injective _ _ (fun a b eq => Prod.ext (Subsingleton.elim _ _) eq),
    measured_keepThen, h, PMF.pure_bind, PMF.map_comp]
  change (measured J σ).map id = _
  exact PMF.map_id _

private theorem measured_applyBefore {Y : Type} [Fintype Y] (U : unitaryGroup (Fin d) ℂ)
    (J : Instrument Y d) (ρ : State d) :
    measured (gateBefore (applyGate U) J) ρ = measured J (Quantum.rotate U ρ) :=
  measured_gateBefore _ _ _ _ (measured_applyGate _ _)

private theorem measured_reverseBefore {Y : Type} [Fintype Y] (U : unitaryGroup (Fin d) ℂ)
    (J : Instrument Y d) (ρ : State d) :
    measured (gateBefore (reverseGate U) J) ρ = measured J (Quantum.rotate (star U) ρ) :=
  measured_gateBefore _ _ _ _ (measured_reverseGate _ _)

private def cycleTail (c : Fin padded) (e : Fin estimates) : Instrument Suffix d :=
  gateBefore (applyGate R.lookahead) <|
    keepThen (sample (PMF.uniformOfFintype (Fin seeds)) d) fun g =>
      keepThen (Quantum.measure (R.read c g)) fun z =>
        gateBefore (reverseGate R.lookahead) (R.repair e c g z)

private def cycleNext (c : Fin padded) : Option (Fin estimates) → Instrument (Option Suffix) d
  | none => sample (PMF.pure none) d
  | some e => readout (cycleTail R c e) some

private def cycle (alive : Bool) (c : Fin padded) : Instrument Cycle d :=
  if alive then keepThen R.estimate (cycleNext R c) else sample (PMF.pure (none, none)) d

/-- Run exactly the continuing slots, followed by the physical stopping
estimate with no read, inverse trial, or repair at that slot. -/
private def runAt (alive : Bool) : (T : ℕ) → (Fin T → Fin padded) → Fin T →
    Instrument (History T padded estimates seeds indices fingerprints × Option (Fin estimates)) d
  | 0, _, j => j.elim0
  | n+1,tape,j => Fin.cases
    (readout (terminal R alive) blank)
    (fun k => readout
      (keepThen (cycle R alive (tape 0)) (fun o =>
        runAt (continues (raw o)) n (Fin.tail tape) k)) (prepend (tape 0))) j

/-- A failure keeps its estimate or repair label. The physical branch also
retains the corresponding quantum state for the instrument interface. -/
def instrument [Nonempty (Fin T)] [Nonempty (Fin padded)] (alive : Bool) : Instrument Code d :=
  keepThen (sample (PMF.uniformOfFintype (Fin T)) d) fun j =>
    keepThen (sample (PMF.uniformOfFintype (Fin T → Fin padded)) d) fun tape => runAt R alive T tape j

private theorem cycle_bind {X : Type} (s : Memory d) (c : Fin padded) (f : Raw → State d → PMF X)
    (dead : ∀ σ, f none σ = f none s.state) :
    (measured (cycle R s.alive c) s.state).bind (fun p => f (raw p.1) p.2) =
      (R.draw s c).bind (fun o => f o (R.advance s c o).state) := by
  cases alive : s.alive with
  | false =>
    simp [cycle, alive, measured_sample, PMF.pure_map, Operations.draw, Operations.advance, raw]
  | true =>
    simp only [cycle, ite_true, measured_keepThen, PMF.bind_bind]
    rw [measured, PMF.bind_map]
    simp only [Function.comp_def, Operations.draw, alive, Bool.not_true, Bool.false_eq_true, ite_false,
      PMF.bind_bind]
    congr 1
    funext e
    cases e with
    | none =>
      change ((measured (cycleNext R c none) (Quantum.posterior R.estimate s.state none)).map
        (fun q => ((none,q.1),q.2))).bind (fun p => f (raw p.1) p.2) =
          (PMF.pure none).bind fun o => f o (R.advance s c o).state
      simp [cycleNext, measured_sample, PMF.pure_map, raw, Operations.advance, dead]
    | some e =>
      change ((measured (cycleNext R c (some e)) (Quantum.posterior R.estimate s.state (some e))).map
        (fun q => ((some e,q.1),q.2))).bind (fun p => f (raw p.1) p.2) = _
      rw [cycleNext, measured_readout_of_injective _ _ (Option.some_injective Suffix)]
      simp only [cycleTail, measured_applyBefore, measured_keepThen, measured_sample,
        measured_reverseBefore, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp,
        Function.comp_def]
      simp only [measured, PMF.bind_map, Function.comp_def, raw,
        Operations.prepared, Operations.repairedInput, Operations.advance]

private def checkpointReport (s : Memory d) (old : Log) (tape : Fin T → Fin padded) (j : Fin T) :
    PMF (Log × Option (Fin estimates × State d)) :=
  (R.kernel.logged.checkpoint (s, old) T tape j).bind fun p => (R.stopEstimate p.1).map (p.2, ·)

private theorem checkpointReport_dead (ρ σ : State d) (old : Log)
    (tape : Fin T → Fin padded) (j : Fin T) :
    checkpointReport R ⟨false,ρ⟩ old tape j = checkpointReport R ⟨false,σ⟩ old tape j := by
  induction T generalizing old with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [checkpointReport, Kernel.checkpoint, Operations.stopEstimate, PMF.pure_map]
    · simpa only [checkpointReport, Kernel.checkpoint, Fin.cases_succ, Kernel.logged,
        Operations.kernel, Operations.draw, Bool.not_false, ite_true, PMF.pure_bind,
        Operations.advance] using ih (old ++ [(tape 0, none)]) (Fin.tail tape) k

private theorem runAt_measured (s : Memory d) (old : Log) (tape : Fin T → Fin padded) (j : Fin T) :
    (measured (runAt R s.alive T tape j) s.state).map (fun p =>
      (old ++ records p.1.1, p.1.2.map (fun e => (e,p.2)))) = checkpointReport R s old tape j := by
  induction T generalizing s old with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [runAt, Fin.cases_zero, measured_readout_of_injective _ _ blank_injective,
        PMF.map_comp, Function.comp_def, blank, records_empty, List.append_nil, checkpointReport,
        Kernel.checkpoint, PMF.pure_bind]
      cases h : s.alive with
      | false => simp [terminal, h, measured_sample, Operations.stopEstimate, PMF.pure_map]
      | true =>
        simp only [terminal, h, ite_true, measured, Operations.stopEstimate, Bool.not_true,
          Bool.false_eq_true, ite_false, PMF.map_comp, Function.comp_def]
        congr 1
        funext e
        cases e <;> rfl
    · simp only [runAt, Fin.cases_succ, measured_readout_of_injective _ _ (prepend_injective _),
        measured_keepThen, PMF.map_bind, PMF.map_comp, Function.comp_def, prepend, records_cons]
      have step (p : Cycle × State d) :
          (measured (runAt R (continues (raw p.1)) T (Fin.tail tape) k) p.2).map
              (fun q => (old ++ (tape 0,raw p.1) :: records q.1.1,
                q.1.2.map (fun e => (e,q.2)))) =
            checkpointReport R ⟨continues (raw p.1),p.2⟩ (old ++ [(tape 0,raw p.1)]) (Fin.tail tape) k := by
        simpa only [List.append_assoc, List.singleton_append] using
          ih ⟨continues (raw p.1),p.2⟩ (old ++ [(tape 0,raw p.1)]) (Fin.tail tape) k
      simp_rw [step]
      rw [cycle_bind R s (tape 0) (fun o ρ =>
        checkpointReport R ⟨continues o,ρ⟩ (old ++ [(tape 0,o)]) (Fin.tail tape) k)
        (fun σ => checkpointReport_dead R σ s.state _ _ _)]
      simp only [checkpointReport, Kernel.checkpoint, Fin.cases_succ, Kernel.logged,
        Operations.kernel, PMF.bind_bind]
      congr 1
      funext o
      rw [← advance_alive R s (tape 0) o]

/-- Decode the capture API's result. All logs survive estimator and repair
failure, while the capture API reports a posterior only on success. -/
def readCapture (p : Code × State d) : Result :=
  ⟨p.1.1, records p.1.2.2.1, p.1.2.2.2.map (fun e => (e,p.2))⟩

private theorem checkpoint_virtual {S O : Type} (K : Kernel S O padded) (s : S)
    (tape : Fin T → Fin padded) (j : Fin T) :
    K.checkpoint s T tape j = (K.run s T tape).map (fun out => K.before s tape out j) := by
  have constant (m : S) : ((K.draw m (tape j)).map (m, ·)).map Prod.fst = PMF.pure m := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  have h := congrArg (fun μ : PMF (S × O) => μ.map Prod.fst) (K.checkpoint_marginal s tape j)
  simpa only [PMF.map_bind, constant, PMF.bind_pure, PMF.map_comp, Function.comp_def] using h.symm

private theorem measureAt_eq_capture (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) :
    (measured (runAt R s.alive T tape j) s.state).map
      (fun p => readCapture ((j,tape,p.1),p.2)) = V19SourceCapture.atStop R s tape j := by
  calc
    _ = (checkpointReport R s [] tape j).map (fun p => ⟨j,p.1,p.2⟩) := by
      rw [← runAt_measured, PMF.map_comp]
      rfl
    _ = _ := by
      rw [V19SourceCapture.atStop_eq_virtual]
      simp only [checkpointReport, checkpoint_virtual, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def, Kernel.logged_before, List.nil_append]

/-- The finite instrument has exactly the capture law, including every
raw record, the optional estimate and the conditional live state. -/
theorem measured_eq_capture [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    (measured (instrument (T := T) R s.alive) s.state).map readCapture = V19SourceCapture.measure R s := by
  simp only [instrument, measured_keepThen, measured_sample, PMF.bind_map, PMF.map_comp,
    PMF.map_bind, Function.comp_def, measureAt_eq_capture, V19SourceCapture.measure]

omit [Nonempty (Fin seeds)] in
private theorem positive_lt (c : Fin padded) (o : Raw) {i : ℕ} (h : R.positive c o = some i) :
    i < indices := by
  rcases o with _ | ⟨e,g,z,ok⟩
  · simp [Operations.positive, Operations.observed, Operations.positiveObserved] at h
  rcases z with _ | ⟨z,fp⟩
  · simp [Operations.positive, Operations.observed, Operations.positiveObserved] at h
  · unfold Operations.positive Operations.observed Operations.positiveObserved at h
    dsimp only [Option.map] at h
    split at h
    · split at h
      · exact (Option.some.inj h) ▸ z.isLt
      · cases h
    · cases h

private theorem firstCandidate_lt (log : Log) (site : Fin sites) {i : ℕ}
    (h : V19SourceCapture.firstCandidate R log site = some i) : i < indices := by
  unfold V19SourceCapture.firstCandidate Kernel.savedLog at h
  obtain ⟨⟨c,o⟩,_,found⟩ := List.exists_of_findSome?_eq_some h
  change ((SourceStopExecution.trace (sites := sites) R.positive
    (fun _ : Fin 1 => c) (fun _ => o) 0).bind fun p =>
      if p.1 = site then some p.2 else none) = some i at found
  by_cases live : c.val < sites
  · cases out : R.positive c o with
    | none => simp [SourceStopExecution.trace, live, out] at found
    | some z =>
      simp only [SourceStopExecution.trace, live, dite_eq_left, out, Option.map_some,
        Option.bind_some] at found
      split at found
      · exact (Option.some.inj found) ▸ positive_lt R c o out
      · cases found
  · simp [SourceStopExecution.trace, live] at found

abbrev Candidates (sites indices : ℕ) := Fin sites → Option (Fin indices)

private def finiteCandidates (log : Log) : Candidates sites indices := fun site =>
  (V19SourceCapture.firstCandidate R log site).pbind fun z h => some ⟨z,firstCandidate_lt R log site h⟩

private theorem finiteCandidates_read (log : Log) (site : Fin sites) :
    (finiteCandidates R log site).map Fin.val = V19SourceCapture.firstCandidate R log site := by
  unfold finiteCandidates
  rw [Option.map_pbind]
  change (V19SourceCapture.firstCandidate R log site).pbind (fun z _ => some z) = _
  cases V19SourceCapture.firstCandidate R log site <;> rfl

abbrev OrderedLabel (T padded estimates seeds indices fingerprints sites : ℕ) :=
  Label T padded estimates seeds indices fingerprints × Candidates sites indices

/-- Keep the finite outcome and attach the exact candidate table evaluated
on the protected source transcript before the native sender continues. -/
def orderedInstrument [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    Instrument (OrderedLabel T padded estimates seeds indices fingerprints sites) d :=
  readout (instrument (T := T) R true) fun y => (y,finiteCandidates R (records y.2.2.1))

structure Saved (T padded estimates seeds indices fingerprints sites : ℕ) where
  stop : Fin T
  records : V19SourceCapture.Records padded estimates seeds indices fingerprints
  estimate : Option (Fin estimates)
  candidates : Fin sites → Option ℕ

/-- Keep the executed source log and candidate table in the private
memory. Unused source-tape coordinates are erased here. -/
def save (y : OrderedLabel T padded estimates seeds indices fingerprints sites) :
    Saved T padded estimates seeds indices fingerprints sites :=
  ⟨y.1.1, records y.1.2.2.1, y.1.2.2.2, fun site => (y.2 site).map Fin.val⟩

def splitHandoff (p : Result × (Fin sites → Option ℕ)) :
    Saved T padded estimates seeds indices fingerprints sites × Option (State d) :=
  (⟨p.1.stop,p.1.records,p.1.terminal.map Prod.fst,p.2⟩,p.1.terminal.map Prod.snd)

/-- The old handoff and the ordered source instrument yield the same
joint law of saved labels and successful conditional states. Failure
labels and their probabilities are included in the equality. -/
theorem orderedInstrument_eq_handoff [Nonempty (Fin T)] [Nonempty (Fin padded)] (ρ : State d) :
    (measured (orderedInstrument (T := T) R) ρ).map (fun p =>
      (save p.1,(save p.1).estimate.map (fun _ => p.2))) =
      (V19SourceCapture.handoff R ⟨true,ρ⟩).map splitHandoff := by
  rw [orderedInstrument, measured_readout_of_injective _ _ (fun _ _ h => Prod.mk.inj h |>.1),
    V19SourceCapture.handoff, ← measured_eq_capture (T := T) R ⟨true,ρ⟩]
  simp only [PMF.map_comp, Function.comp_def]
  congr 1
  funext p
  simp only [readCapture, save, splitHandoff, finiteCandidates_read, Option.map_map]
  cases p.1.2.2.2 <;> rfl

section Native

open NativeSenderOpening

variable {F : NativeTargetHash.Family} {C : Circuit} {W : ℕ}
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (clock : V19OrderedRecorder.SourceClock A n)
  (active : V19PrivateStopping.Active A n)
  (ops : Fin (A.copies.count n) → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices fingerprints Image)
  [Nonempty (Fin T)] [Nonempty (Fin padded)]

local notation "SavedSource" => Saved T padded estimates seeds indices fingerprints sites

/-- Install the physical source measurement at each configured native source cut. -/
def orderedSource (i : Fin (A.copies.count n)) (t : Transcript) (c : C.Control) :
    Instrument (OrderedLabel T padded estimates seeds indices fingerprints sites) C.memory :=
  orderedInstrument (ops i t c)

/-- At the native source clock the selected private memory entry contains
the exact capture log and candidate table. The optional state is the
original capture's successful posterior, with failure kept as `none`. -/
theorem ordered_sourceMeasure_at (i : Fin (A.copies.count n)) (enabled : active i = true)
    (t : Transcript) (c : C.Control) (memory : V19OrderedRecorder.Memory F A n W SavedSource)
    (ρ : State C.memory) :
    (V19OrderedRecorder.sourceMeasure A n clock active (orderedSource (T := T) A n ops)
      (fun _ => save) (clock.tick i) t c memory ρ).map (fun p =>
        (p.1,(p.1.sources i).estimate.map (fun _ => p.2))) =
      (V19SourceCapture.handoff (ops i t c) ⟨true,ρ⟩).map (fun p =>
        let q := splitHandoff p
        ({memory with sources := Function.update memory.sources i q.1},q.2)) := by
  let store (q : SavedSource × Option (State C.memory)) :=
    ({memory with sources := Function.update memory.sources i q.1},q.2)
  rw [V19OrderedRecorder.sourceMeasure_at A n clock active _ _ i enabled, orderedSource, PMF.map_comp]
  change _ = (V19SourceCapture.handoff (ops i t c) ⟨true,ρ⟩).map (store ∘ splitHandoff)
  rw [← PMF.map_comp splitHandoff _ store, ← orderedInstrument_eq_handoff (T := T) (ops i t c) ρ,
    PMF.map_comp]
  congr 1
  funext p
  change ({memory with sources := Function.update memory.sources i (save p.1)},
    ((Function.update memory.sources i (save p.1)) i).estimate.map (fun _ => p.2)) = _
  rw [Function.update_self]
  rfl

end Native

end
end OwfCommit.V19SourceInstrument
