import V19CHVJointOracle

/-! The native ready-stage oracle can be split at its first coarse
record. A checked opening uses the same prefix and calls the same
continuation on the measured register when a second opening is needed. -/
namespace OwfCommit.V19CHVSharedTerminal

open ClassicalInteraction InstrumentComposition ProverInstruments RecorderMarginals
open SourceStopExecution SourceStopExecution.Recorder NativeSourcePair
open V19HeavyParentInstrument V19SourceInstrument V19RecorderInstrument V19CHVJointOracle
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false

open private OwfCommit.V19SourceInstrument.gateBefore OwfCommit.V19SourceInstrument.cycleTail
  OwfCommit.V19SourceInstrument.cycle OwfCommit.V19SourceInstrument.raw
  OwfCommit.V19SourceInstrument.continues OwfCommit.V19SourceInstrument.cycleNext from V19SourceInstrument
open private OwfCommit.V19CHVJointOracle.withCycle OwfCommit.V19CHVJointOracle.lastAt
  OwfCommit.V19CHVJointOracle.lastAt_dead OwfCommit.V19CHVJointOracle.withCycle_dead
  OwfCommit.V19CHVJointOracle.labels_continue OwfCommit.V19CHVJointOracle.labels_report OwfCommit.V19CHVJointOracle.labels_pure
  OwfCommit.V19CHVJointOracle.readyOperations from V19CHVJointOracle
open private OwfCommit.V19CHVSourceInput.reportMap OwfCommit.V19CHVSourceInput.run_reportMap from V19CHVSourceInput
open private OwfCommit.V19SourceInstrument.measured_eq_map_of_weighted
  OwfCommit.V19SourceInstrument.map_apply_injective
  OwfCommit.V19SourceInstrument.unitReference_injective from V19SourceInstrument

section First

variable {d : ℕ}

private theorem gateBefore_branch {Z : Type} [Fintype Z] (U : Instrument Unit d)
    (K : Instrument Z d) {r : ℕ} (σ : JointOperator d r) (z : Z) :
    (OwfCommit.V19SourceInstrument.gateBefore U K).branch z σ = K.branch z (U.branch () σ) := by
  rw [OwfCommit.V19SourceInstrument.gateBefore, readout_branch, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
  · simpa only [ite_true] using keepThen_branch U (fun _ => K) σ () z
  · intro a _ ne
    simp only [ite_eq_right ne]

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image) [Nonempty (Fin seeds)]

/-- The original forward lookahead, followed by the fresh seed and the
original coarse basis projector. No witness is measured here. -/
def firstRead (c : Fin padded) : Instrument (Fin seeds × Record indices fingerprints) d :=
  OwfCommit.V19SourceInstrument.gateBefore (RecorderInstrument.applyGate R.lookahead)
    (keepThen (sample (PMF.uniformOfFintype (Fin seeds)) d) fun g => Quantum.measure (R.read c g))

/-- Resume the original cycle on the coarse projected state: undo the
first lookahead then apply that exact estimate-, seed- and label-dependent
repair. -/
def repairRead (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) : Instrument Bool d :=
  OwfCommit.V19SourceInstrument.gateBefore (RecorderInstrument.reverseGate R.lookahead) (R.repair e c g z)

theorem firstRead_branch (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints)
    {r : ℕ} (ρ : JointOperator d r) :
    (firstRead R c).branch (g,z) ρ =
      (Quantum.measure (R.read c g)).branch z
        ((sample (PMF.uniformOfFintype (Fin seeds)) d).branch g
          ((RecorderInstrument.applyGate R.lookahead).branch () ρ)) := by
  rw [firstRead, gateBefore_branch, keepThen_branch]

omit [Nonempty (Fin seeds)] in
theorem repairRead_branch (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) (ok : Bool) {r : ℕ} (ρ : JointOperator d r) :
    (repairRead R e c g z).branch ok ρ =
      (R.repair e c g z).branch ok ((RecorderInstrument.reverseGate R.lookahead).branch () ρ) :=
  gateBefore_branch _ _ ρ ok

/-- This decomposition is an operator identity, valid even when the
preparation is entangled with an arbitrary inaccessible reference. -/
theorem cycleTail_branch (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) (ok : Bool) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.V19SourceInstrument.cycleTail R c e).branch (g,z,ok) ρ =
      (repairRead R e c g z).branch ok ((firstRead R c).branch (g,z) ρ) := by
  rw [OwfCommit.V19SourceInstrument.cycleTail, gateBefore_branch, keepThen_branch, keepThen_branch,
    firstRead_branch]
  rfl

private theorem split_branch (e : Fin estimates) (c : Fin padded)
    (q : Fin seeds × Record indices fingerprints × Bool) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.V19SourceInstrument.cycleTail R c e).branch q ρ =
      (keepThen (firstRead R c) (fun a => repairRead R e c a.1 a.2)).branch ((q.1,q.2.1),q.2.2) ρ := by
  rw [keepThen_branch]
  exact cycleTail_branch R e c q.1 q.2.1 q.2.2 ρ

private abbrev Tail := Fin seeds × Record indices fingerprints × Bool

private def regroup : Tail (seeds := seeds) (indices := indices) (fingerprints := fingerprints) ≃
    (Fin seeds × Record indices fingerprints) × Bool := (Equiv.prodAssoc _ _ _).symm

/-- Honest use of the split oracle reads only the coarse record, then
resumes with the same unnormalized branch. -/
theorem split_measured (e : Fin estimates) (c : Fin padded) (ρ : State d) :
    measured (OwfCommit.V19SourceInstrument.cycleTail R c e) ρ =
      (measured (firstRead R c) ρ).bind fun a =>
        (measured (repairRead R e c a.1.1 a.1.2) a.2).map fun q => ((a.1.1,a.1.2,q.1),q.2) := by
  let J := keepThen (firstRead R c) (fun a => repairRead R e c a.1 a.2)
  let e₀ : Tail (seeds := seeds) (indices := indices) (fingerprints := fingerprints) ≃
    (Fin seeds × Record indices fingerprints) × Bool := regroup
  have measure : measured (OwfCommit.V19SourceInstrument.cycleTail R c e) ρ =
      (measured J ρ).map (fun q => (e₀.symm q.1,q.2)) := by
    let μ := (Quantum.law J ρ).map e₀.symm
    have h := OwfCommit.V19SourceInstrument.measured_eq_map_of_weighted
      (OwfCommit.V19SourceInstrument.cycleTail R c e) ρ μ (fun q => Quantum.posterior J ρ (e₀ q)) (by
        intro q
        have point : μ q = Quantum.law J ρ (e₀ q) := by
          change ((Quantum.law J ρ).map e₀.symm) q = _
          rw [← e₀.symm_apply_apply q, OwfCommit.V19SourceInstrument.map_apply_injective _ _ e₀.symm.injective,
            Equiv.apply_symm_apply]
        rw [point, Quantum.posterior_weight]
        change SourceRootReadout.branchOperator J (e₀ q) ρ.density =
          SourceRootReadout.branchOperator (OwfCommit.V19SourceInstrument.cycleTail R c e) q ρ.density
        apply OwfCommit.V19SourceInstrument.unitReference_injective
        rw [← SourceRootReadout.unitReference_branch, ← SourceRootReadout.unitReference_branch]
        exact (split_branch R e c q _).symm)
    rw [h, measured, PMF.map_comp, PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext q
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [measure]
  dsimp only [J]
  rw [measured_keepThen, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext a
  rw [PMF.map_comp]
  rfl

private abbrev First := Outcome estimates seeds indices fingerprints
private abbrev Last := Final d estimates seeds
private abbrev Output := Option (Sum (First (estimates := estimates) (seeds := seeds) (indices := indices)
  (fingerprints := fingerprints) × Last (d := d) (estimates := estimates) (seeds := seeds))
  (Last (d := d) (estimates := estimates) (seeds := seeds)))

/-- The second opening uses the same native reverse and repair as the
honest pair and then the same native suffix, including the terminal estimate. -/
def resumeToLast (e : Fin estimates) (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) : Program
      (Bool × Last (d := d) (estimates := estimates) (seeds := seeds)) d where
  Path := Σ ok : Bool, (OwfCommit.V19CHVJointOracle.lastAt R ok T tape j).Path
  pathFintype := inferInstance
  instrument := keepDependent (repairRead R e c g z)
    (fun ok => (OwfCommit.V19CHVJointOracle.lastAt R ok T tape j).instrument)
  report q := (q.1, (OwfCommit.V19CHVJointOracle.lastAt R q.1 T tape j).report q.2)

private theorem resumeToLast_seq (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    resumeToLast R e c g z tape j =
      (Program.ofInstrument (repairRead R e c g z)).continueWith (fun ok =>
        OwfCommit.V19CHVSourceInput.reportMap (OwfCommit.V19CHVJointOracle.lastAt R ok T tape j) (ok, ·)) := rfl

theorem resumeToLast_branch (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T)
    (q : Σ ok : Bool, (OwfCommit.V19CHVJointOracle.lastAt R ok T tape j).Path) {r : ℕ} (ρ : JointOperator d r) :
    (resumeToLast R e c g z tape j).instrument.branch q ρ =
      (OwfCommit.V19CHVJointOracle.lastAt R q.1 T tape j).instrument.branch q.2
        ((repairRead R e c g z).branch q.1 ρ) :=
  keepDependent_branch (repairRead R e c g z) (fun ok =>
    (OwfCommit.V19CHVJointOracle.lastAt R ok T tape j).instrument) ρ q.1 q.2

omit [Nonempty (Fin seeds)] in
/-- A first match reads the actual prepared basis, rather than trying
to recover the first witness from the coarse label. -/
def readFirstMatch (e : Fin estimates) (g : Fin seeds) :
    Program (Last (d := d) (estimates := estimates) (seeds := seeds)) d :=
  OwfCommit.V19CHVSourceInput.reportMap (Program.ofInstrument (Quantum.measure id))
    (fun w : Fin d => some (e,g,w))

private def continueFirst (e : Fin estimates) (c : Fin padded)
    (g : Fin seeds) (z : Record indices fingerprints) {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    Program (Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints)) d :=
  OwfCommit.V19CHVSourceInput.reportMap (resumeToLast R e c g z tape j) fun q => some (.inl (some (e,g,z,q.1),q.2))

def finishFirst (target : Option (Fin indices → Bool)) (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (a : Fin seeds × Record indices fingerprints) :
    Program (Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints)) d :=
  match target with
  | none => continueFirst R e c a.1 a.2 tape j
  | some hit =>
    match a.2 with
    | none => Program.pure none d
    | some (index,_) =>
      if hit index then OwfCommit.V19CHVSourceInput.reportMap (readFirstMatch (d := d) e a.1) (some ∘ Sum.inr)
      else continueFirst R e c a.1 a.2 tape j

/-- Execute the first chosen cycle. The honest view continues on the
coarse branch. The checked view returns on a first match, continues on
a valid mismatch, and stops on an invalid record. -/
def firstThen (target : Option (Fin indices → Bool)) (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    Program (Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints)) d where
  Path := Σ a : Fin seeds × Record indices fingerprints, (finishFirst R target e c tape j a).Path
  pathFintype := inferInstance
  instrument := keepDependent (firstRead R c) (fun a => (finishFirst R target e c tape j a).instrument)
  report q := (finishFirst R target e c tape j q.1).report q.2

theorem firstThen_seq (target : Option (Fin indices → Bool)) (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    firstThen R target e c tape j =
    (Program.ofInstrument (firstRead R c)).continueWith (finishFirst R target e c tape j) := rfl

theorem firstThen_branch (target : Option (Fin indices → Bool)) (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T)
    (q : Σ a : Fin seeds × Record indices fingerprints, (finishFirst R target e c tape j a).Path)
    {r : ℕ} (ρ : JointOperator d r) :
    (firstThen R target e c tape j).instrument.branch q ρ =
      (finishFirst R target e c tape j q.1).instrument.branch q.2 ((firstRead R c).branch q.1 ρ) :=
  keepDependent_branch (firstRead R c) (fun a =>
    (finishFirst R target e c tape j a).instrument) ρ q.1 q.2

private def honestProjection :
    Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) →
      Option (First (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) ×
        Last (d := d) (estimates := estimates) (seeds := seeds))
  | some (.inl p) => some p
  | _ => none

private theorem firstThen_honest (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    (labels (firstThen R none e c tape j) ρ).map honestProjection =
      (measured (OwfCommit.V19SourceInstrument.cycleTail R c e) ρ).bind fun a =>
        (labels (OwfCommit.V19CHVJointOracle.lastAt R a.1.2.2 T tape j) a.2).map
          (fun out => some (some (e,a.1.1,a.1.2.1,a.1.2.2),out)) := by
  rw [firstThen_seq, OwfCommit.V19CHVJointOracle.labels_continue, Program.run_ofInstrument,
    PMF.map_bind, split_measured, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext a
  rw [finishFirst, continueFirst, OwfCommit.V19CHVJointOracle.labels_report, PMF.map_comp,
    resumeToLast_seq, OwfCommit.V19CHVJointOracle.labels_continue, Program.run_ofInstrument,
    PMF.map_bind, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext q
  rw [OwfCommit.V19CHVJointOracle.labels_report, PMF.map_comp]
  rfl

private def deadResult (target : Option (Fin indices → Bool)) :
    Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) :=
  target.elim (some (.inl (none,none))) (fun _ => none)

private def firstAt (target : Option (Fin indices → Bool)) (alive : Bool) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    Program (Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints)) d :=
  if alive then (Program.ofInstrument R.estimate).continueWith fun
    | none => Program.pure (deadResult target) d
    | some e => firstThen R target e c tape j
  else Program.pure (deadResult target) d

private theorem firstAt_honest (alive : Bool) (c : Fin padded) {T : ℕ} (tape : Fin T → Fin padded)
    (j : Fin T) (ρ : State d) :
    (labels (firstAt R none alive c tape j) ρ).map honestProjection =
      labels (OwfCommit.V19CHVJointOracle.withCycle R alive c (fun a =>
        OwfCommit.V19CHVSourceInput.reportMap
          (OwfCommit.V19CHVJointOracle.lastAt R (OwfCommit.V19SourceInstrument.continues a) T tape j)
          (fun out => some (a,out)))) ρ := by
  cases alive with
  | false =>
    rw [OwfCommit.V19CHVJointOracle.withCycle_dead, OwfCommit.V19CHVJointOracle.labels_report,
      OwfCommit.V19SourceInstrument.continues, Option.any_none, OwfCommit.V19CHVJointOracle.lastAt_dead]
    simp [firstAt, deadResult, honestProjection, OwfCommit.V19CHVJointOracle.labels_pure, PMF.pure_map]
  | true =>
    simp only [firstAt, ite_true, OwfCommit.V19CHVJointOracle.withCycle,
      OwfCommit.V19CHVJointOracle.labels_continue, Program.run_ofInstrument, PMF.map_bind,
      OwfCommit.V19SourceInstrument.cycle, measured_keepThen, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    apply congrArg (PMF.bind _)
    funext q
    rcases q with ⟨_ | e,σ⟩
    · simp only [OwfCommit.V19SourceInstrument.cycleNext, measured_sample, PMF.pure_map, PMF.pure_bind,
        OwfCommit.V19SourceInstrument.raw, OwfCommit.V19SourceInstrument.continues, Option.any_none,
        OwfCommit.V19CHVJointOracle.labels_report, OwfCommit.V19CHVJointOracle.lastAt_dead,
        OwfCommit.V19CHVJointOracle.labels_pure, deadResult]
      rfl
    · simp only [OwfCommit.V19SourceInstrument.cycleNext,
        measured_readout_of_injective _ _ (Option.some_injective _), PMF.bind_map, Function.comp_def,
        OwfCommit.V19SourceInstrument.raw, OwfCommit.V19SourceInstrument.continues, Option.any_some,
        OwfCommit.V19CHVJointOracle.labels_report]
      exact firstThen_honest R e c tape j σ

/-- One ready-stage oracle with two observation policies. The target
test is first consulted after the shared preparation and coarse read. -/
def terminalProgram (target : Option (Fin indices → Bool)) (alive : Bool) :
    (T : ℕ) → (Fin T → Fin padded) → Fin T → Fin T →
    Program (Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints)) d
  | 0, _, i, _ => i.elim0
  | T+1, tape, i, j => Fin.cases (Program.pure none d) (fun j' =>
      Fin.cases (firstAt R target alive (tape 0) (Fin.tail tape) j') (fun i' =>
        OwfCommit.V19CHVJointOracle.withCycle R alive (tape 0) fun o =>
          terminalProgram target (OwfCommit.V19SourceInstrument.continues o) T (Fin.tail tape) i' j') i) j

/-- Under the honest observation policy the shared implementation
reproduces the original pair oracle for any sender state. -/
theorem terminalProgram_honest (alive : Bool) {T : ℕ} (tape : Fin T → Fin padded)
    (i j : Fin T) (ρ : State d) :
    (labels (terminalProgram R none alive T tape i j) ρ).map honestProjection =
      labels (pairProgram R alive T tape i j) ρ := by
  induction T generalizing alive ρ with
  | zero => exact i.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [terminalProgram, pairProgram, OwfCommit.V19CHVJointOracle.labels_pure,
        PMF.pure_map, honestProjection]
    · refine Fin.cases ?_ (fun i' => ?_) i
      · simpa only [terminalProgram, pairProgram, Fin.cases_zero, Fin.cases_succ] using
          firstAt_honest R alive (tape 0) (Fin.tail tape) j' ρ
      · simp only [terminalProgram, pairProgram, Fin.cases_succ, OwfCommit.V19CHVJointOracle.withCycle,
          OwfCommit.V19CHVJointOracle.labels_continue, Program.run_ofInstrument, PMF.map_bind, Function.comp_def]
        apply congrArg (PMF.bind _)
        funext p
        exact ih (OwfCommit.V19SourceInstrument.continues (OwfCommit.V19SourceInstrument.raw p.1))
          (Fin.tail tape) i' j' p.2

private def selectLast (site : Fin sites) (target : Fin indices → Bool) :
    Output (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Last (d := d) (estimates := estimates) (seeds := seeds)
  | none => none
  | some x => (x.elim Prod.snd id).filter (fun q => R.accepted q.2.2 && target (R.index site q.2.2))

/-- Check the actual basis witness against the requested public bucket.
The same native source validity rule is used at both endpoints. -/
def checkedProgram (site : Fin sites) (target : Fin indices → Bool) (alive : Bool)
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) :
    Program (Last (d := d) (estimates := estimates) (seeds := seeds)) d :=
  OwfCommit.V19CHVSourceInput.reportMap (terminalProgram R (some target) alive T tape i j) (selectLast R site target)

theorem checked_accepted (site : Fin sites) (target : Fin indices → Bool) (alive : Bool)
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T)
    (o : (checkedProgram R site target alive tape i j).Path) (e : Fin estimates) (g : Fin seeds) (w : Fin d)
    (reported : (checkedProgram R site target alive tape i j).report o = some (e,g,w)) :
    R.accepted w = true ∧ target (R.index site w) = true := by
  generalize out : (terminalProgram R (some target) alive T tape i j).report o = q
  change selectLast R site target ((terminalProgram R (some target) alive T tape i j).report o) = _ at reported
  rw [out] at reported
  cases q with
  | none => simp [selectLast] at reported
  | some x =>
    change (x.elim Prod.snd id).filter _ = some _ at reported
    exact Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp reported).2

end First

section Ready

open NativeIHSource InteractiveHashing

variable {Θ S : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}
  (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)
  [Nonempty (Fin seeds)]
  (control : P.Control) (τ : PublicTranscript m k)
  (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
    (indices := indices) P.format control.1)

local notation "R" => (OwfCommit.V19CHVJointOracle.readyOperations P control τ B)
local notation "choice" => (control.2)

/-- Route a checked post-IH terminal through the native ready oracle.
Only a matched, verified opening of this actual IH wire is returned. -/
def readyChecked (target : Bits (k+m)) : Program (Final d estimates seeds) d :=
  checkedProgram R (choice).site (fun z => decide (lookupIndex P.index τ z = target))
    B.start.alive (choice).schedule (choice).slots.1 (choice).slots.2

theorem readyChecked_valid (target : Bits (k+m)) (o : (readyChecked P control τ B target).Path)
    (e : Fin estimates) (g : Fin seeds) (w : Fin d)
    (reported : (readyChecked P control τ B target).report o = some (e,g,w)) :
    verifyWireLabel m k (encodeFrom 0 τ) (List.ofFn (P.index (B.base.index (choice).site w)))
      (List.ofFn (P.format.label control.1 (B.sourceSeed w) (B.base.image (choice).site w))) = true ∧
    lookupIndex P.index τ (B.base.index (choice).site w) = target := by
  have checked := checked_accepted R (choice).site (fun z => decide (lookupIndex P.index τ z = target))
    B.start.alive (choice).schedule (choice).slots.1 (choice).slots.2 o e g w reported
  exact ⟨B.acceptedAt_wire (choice).site P.index τ w checked.1, of_decide_eq_true checked.2⟩

/-- The honest alphabet of the same ready oracle. The program sees no
target and keeps exactly the coarse first and full second reports. -/
def readyHonest : Program
    (Option (NativePairReadout.Readouts (Θ := Θ) (m := m) (k := k) (d := d)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints))) d :=
  OwfCommit.V19CHVSourceInput.reportMap
    (terminalProgram R none B.start.alive T (choice).schedule (choice).slots.1 (choice).slots.2)
    ((Option.map fun (first,last) =>
      ⟨control.1,τ,coarseRecord first, (fullOpening R (choice).site last).map
        (fun o => (o,fingerprintObservation R (choice).site o.witness))⟩) ∘ honestProjection)

theorem readyHonest_law (ρ : State d) : labels (readyHonest P control τ B) ρ =
    labels (readyProgram P control τ B) ρ := by
  rw [readyHonest, readyProgram, OwfCommit.V19CHVJointOracle.labels_report,
    OwfCommit.V19CHVJointOracle.labels_report, ← terminalProgram_honest R B.start.alive (choice).schedule
      (choice).slots.1 (choice).slots.2 ρ, PMF.map_comp]

theorem readyHonest_native :
    labels (readyHonest P control τ B) B.start.state = NativePairReadout.readReady P control τ B :=
  (readyHonest_law P control τ B B.start.state).trans (readyProgram_law P control τ B)

end Ready
end
end OwfCommit.V19CHVSharedTerminal
