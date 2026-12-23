import V19CHVSharedTerminal

/-! In a returned native opening the seed belongs to that particular
opening. Repairs may depend on an earlier seed. -/
namespace OwfCommit.V19CHVNativeFresh

open ClassicalInteraction Matrix ProverInstruments NativeSourcePair
open SourceStopExecution SourceStopExecution.Recorder
open V19CHVJointOracle V19CHVSharedTerminal V19RecorderInstrument V19SourceInstrument
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.SourceStopExecution.Quantum.projector
  OwfCommit.SourceStopExecution.Quantum.projector_adjoint from SourceStopExecution
open private OwfCommit.V19SourceInstrument.measured_applyBefore
  OwfCommit.V19SourceInstrument.map_apply_injective
  OwfCommit.V19SourceInstrument.continues OwfCommit.V19SourceInstrument.raw from V19SourceInstrument
open private OwfCommit.V19CHVJointOracle.lastAt OwfCommit.V19CHVJointOracle.lastAt_law
  OwfCommit.V19CHVJointOracle.lastAfter_law OwfCommit.V19CHVJointOracle.withCycle
  OwfCommit.V19CHVJointOracle.labels_continue OwfCommit.V19CHVJointOracle.labels_report
  OwfCommit.V19CHVJointOracle.labels_pure OwfCommit.V19CHVJointOracle.labels_instrument from V19CHVJointOracle
open private OwfCommit.V19CHVSharedTerminal.Output OwfCommit.V19CHVSharedTerminal.firstAt
  OwfCommit.V19CHVSharedTerminal.deadResult OwfCommit.V19CHVSharedTerminal.continueFirst
  OwfCommit.V19CHVSharedTerminal.resumeToLast_seq OwfCommit.V19CHVSharedTerminal.selectLast
  from V19CHVSharedTerminal

/-- The actual weight of a fine basis read after observing a coarse
projector. Cross terms inside the coarse fiber remain in the posterior. -/
theorem coarse_basis_weight {d : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (read : Fin d → Z) (ρ : State d) (z : Z) (w : Fin d) :
    Quantum.law (Quantum.measure read) ρ z * Quantum.basis (Quantum.posterior (Quantum.measure read) ρ z) w =
      if read w = z then Quantum.basis ρ w else 0 := by
  let M := Quantum.measure read
  have entry := congrArg (fun A : Operator d => (A w w).re) (Quantum.posterior_weight M ρ z)
  change (((Quantum.law M ρ z).toReal • (Quantum.posterior M ρ z).density) w w).re =
    ((∑ _ : Fin 1, OwfCommit.SourceStopExecution.Quantum.projector read z * ρ.density *
      (OwfCommit.SourceStopExecution.Quantum.projector read z)ᴴ) w w).re at entry
  simp only [Fintype.sum_unique, OwfCommit.SourceStopExecution.Quantum.projector,
    Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul] at entry
  rw [Quantum.basis_apply, Quantum.basis_apply, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (Quantum.law M ρ) z),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  change ENNReal.ofReal ((Quantum.law M ρ z).toReal * ((Quantum.posterior M ρ z).density w w).re) = _
  rw [entry]
  by_cases h : read w = z <;> simp [h]

private theorem coarse_full {d : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (read : Fin d → Z) (ρ : State d) :
    ((Quantum.law (Quantum.measure read) ρ).bind fun z =>
      (Quantum.basis (Quantum.posterior (Quantum.measure read) ρ z)).map (z, ·)) =
        (Quantum.basis ρ).map (fun w => (read w,w)) := by
  ext ⟨z,w⟩
  rw [PMF.bind_apply, tsum_eq_single z,
    OwfCommit.V19SourceInstrument.map_apply_injective _ _ (fun _ _ eq => (Prod.mk.inj eq).2),
    coarse_basis_weight]
  · rw [PMF.map_apply, tsum_eq_single w]
    · simp only [Prod.mk.injEq, and_true]
      by_cases h : read w = z
      · simp [h]
      · simp [h, Ne.symm h]
    · intro u ne
      simp [Ne.symm ne]
  · intro z' ne
    rw [PMF.map_apply]
    simp [Ne.symm ne]

section Seeds

variable {d estimates seeds : ℕ}
private abbrev Last := Final d estimates seeds

/-- Equal mass for every choice of the returned opening's seed, at
each fixed estimate and basis witness. The abort atom is unrestricted. -/
def Uniform (μ : PMF (Last (d := d) (estimates := estimates) (seeds := seeds))) : Prop :=
  ∀ (e : Fin estimates) (w : Fin d) (g g' : Fin seeds), μ (some (e,g,w)) = μ (some (e,g',w))

private theorem uniform_bind {A : Type} (p : PMF A) (next : A → PMF (Last (d := d)
    (estimates := estimates) (seeds := seeds))) (h : ∀ a, Uniform (next a)) : Uniform (p.bind next) := by
  intro e w g g'
  rw [PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun a => congrArg (p a * ·) (h a e w g g')

private theorem uniform_none :
    Uniform (PMF.pure (none : Last (d := d) (estimates := estimates) (seeds := seeds))) := by
  intro e w g g'
  simp [PMF.pure_apply]

private theorem uniform_seed [Nonempty (Fin seeds)] (e : Fin estimates) (w : Fin d) :
    Uniform ((PMF.uniformOfFintype (Fin seeds)).map
      (fun g => (some (e,g,w) : Last (d := d) (estimates := estimates) (seeds := seeds)))) := by
  intro e' w' g g'
  rw [PMF.map_apply, PMF.map_apply, tsum_eq_single g, tsum_eq_single g']
  · simp only [PMF.uniformOfFintype_apply, Option.some.injEq, Prod.mk.injEq, true_and]
  all_goals intro a ne; simp [Ne.symm ne]

end Seeds

section Native

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image) [Nonempty (Fin seeds)]

private abbrev Result := OwfCommit.V19CHVSharedTerminal.Output (d := d) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)

private def early : Result (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
    (fingerprints := fingerprints) → Last (d := d) (estimates := estimates) (seeds := seeds)
  | some (.inr last) => last
  | _ => none

private def late : Result (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
    (fingerprints := fingerprints) → Last (d := d) (estimates := estimates) (seeds := seeds)
  | some (.inl (_,last)) => last
  | _ => none

private theorem lastAt_uniform (alive : Bool) {T : ℕ} (tape : Fin T → Fin padded)
    (j : Fin T) (ρ : State d) :
    Uniform (labels (OwfCommit.V19CHVJointOracle.lastAt R alive T tape j) ρ) := by
  rw [show labels (OwfCommit.V19CHVJointOracle.lastAt R alive T tape j) ρ = _ from
    OwfCommit.V19CHVJointOracle.lastAt_law R (⟨alive,ρ⟩,[]) tape j]
  apply uniform_bind _ _ (fun a => ?_)
  unfold terminal
  apply uniform_bind _ _
  intro e
  rcases e with _ | ⟨e,σ⟩
  · exact uniform_none
  · unfold witnessRead
    change Uniform ((PMF.uniformOfFintype (Fin seeds)).bind fun g =>
      (Quantum.basis (Quantum.rotate R.lookahead σ)).bind (PMF.pure ∘ fun w => some (e,g,w)))
    rw [PMF.bind_comm]
    exact uniform_bind _ _ (fun w => uniform_seed e w)

omit [Nonempty (Fin seeds)] in
private theorem firstMatch_law (e : Fin estimates) (g : Fin seeds) (ρ : State d) :
    labels (readFirstMatch (d := d) e g) ρ = (Quantum.basis ρ).map (fun w => some (e,g,w)) := by
  rw [readFirstMatch,OwfCommit.V19CHVJointOracle.labels_report,OwfCommit.V19CHVJointOracle.labels_instrument]
  rfl

private theorem continue_early (e : Fin estimates) (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    (labels (OwfCommit.V19CHVSharedTerminal.continueFirst R e c g z tape j) ρ).map early = PMF.pure none := by
  rw [OwfCommit.V19CHVSharedTerminal.continueFirst,OwfCommit.V19CHVJointOracle.labels_report,PMF.map_comp]
  exact PMF.map_const _ _

private theorem continue_late (e : Fin estimates) (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    Uniform ((labels (OwfCommit.V19CHVSharedTerminal.continueFirst R e c g z tape j) ρ).map late) := by
  simp only [OwfCommit.V19CHVSharedTerminal.continueFirst,OwfCommit.V19CHVJointOracle.labels_report,PMF.map_comp,
    OwfCommit.V19CHVSharedTerminal.resumeToLast_seq,OwfCommit.V19CHVJointOracle.labels_continue,
    V19HeavyParentInstrument.Program.run_ofInstrument,PMF.map_bind]
  apply uniform_bind _ _
  intro a
  change Uniform ((labels (OwfCommit.V19CHVJointOracle.lastAt R a.1 T tape j) a.2).map id)
  rw [PMF.map_id]
  exact lastAt_uniform R a.1 tape j a.2

private theorem first_early_slice (hit : Fin indices → Bool) (e : Fin estimates)
    (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    (labels (finishFirst R (some hit) e c tape j (g,z)) ρ).map early =
      (Quantum.basis ρ).map (fun w => if z.any (fun a => hit a.1) then some (e,g,w) else none) := by
  rcases z with _ | ⟨idx,fp⟩
  · simp only [finishFirst,OwfCommit.V19CHVJointOracle.labels_pure,PMF.pure_map,early,Option.any_none]
    exact (PMF.map_const _ _).symm
  · cases test : hit idx with
    | false =>
      simp only [finishFirst,test,Bool.false_eq_true,ite_false,Option.any_some]
      rw [continue_early]
      exact (PMF.map_const _ _).symm
    | true =>
      simp only [finishFirst,test,ite_true,OwfCommit.V19CHVJointOracle.labels_report,PMF.map_comp,Option.any_some]
      rw [firstMatch_law,PMF.map_comp]
      rfl

private theorem first_late_slice (hit : Fin indices → Bool) (e : Fin estimates)
    (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    Uniform ((labels (finishFirst R (some hit) e c tape j (g,z)) ρ).map late) := by
  rcases z with _ | ⟨idx,fp⟩
  · simpa only [finishFirst,OwfCommit.V19CHVJointOracle.labels_pure,PMF.pure_map,late] using
      (uniform_none (d := d) (estimates := estimates) (seeds := seeds))
  · cases test : hit idx with
    | false =>
      simpa only [finishFirst,test,Bool.false_eq_true,ite_false] using
        continue_late R e c g (some (idx,fp)) tape j ρ
    | true =>
      simp only [finishFirst,test,ite_true,OwfCommit.V19CHVJointOracle.labels_report,PMF.map_comp]
      rw [show late ∘ (some ∘ Sum.inr) = Function.const _ none by rfl,PMF.map_const]
      exact uniform_none

omit [Nonempty (Fin seeds)] in
private theorem independent_hit (hit : Fin indices → Bool) (c : Fin padded) (g : Fin seeds) (w : Fin d) :
    (R.read c g w).any (fun a => hit a.1) =
      if h : c.val < sites then R.accepted w && hit (R.index ⟨c.val,h⟩ w) else false := by
  unfold Operations.read
  split <;> simp
  rename_i real
  cases R.accepted w <;> simp

private theorem firstThen_uniform (hit : Fin indices → Bool) (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    Uniform ((labels (firstThen R (some hit) e c tape j) ρ).map early) ∧
      Uniform ((labels (firstThen R (some hit) e c tape j) ρ).map late) := by
  simp only [firstThen_seq,OwfCommit.V19CHVJointOracle.labels_continue,
    V19HeavyParentInstrument.Program.run_ofInstrument,PMF.map_bind]
  constructor
  · rw [firstRead,OwfCommit.V19SourceInstrument.measured_applyBefore,measured_keepThen,measured_sample,
      PMF.bind_bind,PMF.bind_map]
    simp only [PMF.bind_map, Function.comp_def, first_early_slice]
    let σ := Quantum.rotate R.lookahead ρ
    let ok := fun w => if h : c.val < sites then R.accepted w && hit (R.index ⟨c.val,h⟩ w) else false
    have slice (g : Fin seeds) :
        (measured (Quantum.measure (R.read c g)) σ).bind (fun z =>
          (Quantum.basis z.2).map fun w => if z.1.any (fun a => hit a.1) then some (e,g,w) else none) =
        (Quantum.basis σ).map (fun w => if ok w then some (e,g,w) else none) := by
      let out := fun (p : Record indices fingerprints × Fin d) =>
        if p.1.any (fun a => hit a.1) then some (e,g,p.2) else none
      have eq := congrArg (PMF.map out) (coarse_full (R.read c g) σ)
      simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,out,independent_hit] at eq
      simpa only [measured,PMF.bind_map,Function.comp_def,ok] using eq
    have early_eq := congrArg (PMF.bind (PMF.uniformOfFintype (Fin seeds))) (funext slice)
    refine early_eq.symm ▸ ?_
    change Uniform ((PMF.uniformOfFintype (Fin seeds)).bind fun g =>
      (Quantum.basis σ).bind (PMF.pure ∘ fun w => if ok w then some (e,g,w) else none))
    rw [PMF.bind_comm]
    apply uniform_bind _ _
    intro w
    cases test : ok w with
    | false =>
      simpa only [Function.comp_def,test,Bool.false_eq_true,ite_false,PMF.bind_const] using
        (uniform_none (d := d) (estimates := estimates) (seeds := seeds))
    | true =>
      simp only [Function.comp_def,test,ite_true]
      exact uniform_seed e w
  · exact uniform_bind _ _ (fun a => first_late_slice R hit e c a.1.1 a.1.2 tape j a.2)

private def FreshResult (μ : PMF (Result (d := d) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))) : Prop :=
  Uniform (μ.map early) ∧ Uniform (μ.map late)

omit [Nonempty (Fin seeds)] in
private theorem fresh_bind {A : Type} (p : PMF A) (next : A → PMF (Result (d := d)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints)))
    (fresh : ∀ a, FreshResult (next a)) : FreshResult (p.bind next) :=
  ⟨by rw [PMF.map_bind]; exact uniform_bind _ _ (fun a => (fresh a).1),
   by rw [PMF.map_bind]; exact uniform_bind _ _ (fun a => (fresh a).2)⟩

omit [Nonempty (Fin seeds)] in
private theorem fresh_abort :
    FreshResult (PMF.pure (none : Result (d := d) (estimates := estimates)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints))) := by
  exact ⟨by rw [PMF.pure_map]; exact uniform_none,by rw [PMF.pure_map]; exact uniform_none⟩

private theorem firstAt_uniform (hit : Fin indices → Bool) (alive : Bool) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    FreshResult (labels (OwfCommit.V19CHVSharedTerminal.firstAt R (some hit) alive c tape j) ρ) := by
  cases alive
  · simpa only [OwfCommit.V19CHVSharedTerminal.firstAt,Bool.false_eq_true,ite_false,
      OwfCommit.V19CHVSharedTerminal.deadResult,Option.elim_some,OwfCommit.V19CHVJointOracle.labels_pure] using
      (fresh_abort (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
        (fingerprints := fingerprints))
  · simp only [OwfCommit.V19CHVSharedTerminal.firstAt,ite_true,OwfCommit.V19CHVJointOracle.labels_continue]
    apply fresh_bind _ _
    rintro ⟨_ | e,σ⟩
    · simpa only [OwfCommit.V19CHVSharedTerminal.deadResult,Option.elim_some,
        OwfCommit.V19CHVJointOracle.labels_pure] using
        (fresh_abort (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
          (fingerprints := fingerprints))
    · exact firstThen_uniform R hit e c tape j σ

private theorem terminal_uniform (hit : Fin indices → Bool) (alive : Bool)
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) (ρ : State d) :
    FreshResult (labels (terminalProgram R (some hit) alive T tape i j) ρ) := by
  induction T generalizing alive ρ with
  | zero => exact i.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [terminalProgram,Fin.cases_zero,OwfCommit.V19CHVJointOracle.labels_pure] using
        (fresh_abort (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
          (fingerprints := fingerprints))
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact firstAt_uniform R hit alive (tape 0) (Fin.tail tape) j ρ
      · simp only [terminalProgram,Fin.cases_succ,OwfCommit.V19CHVJointOracle.withCycle,
          OwfCommit.V19CHVJointOracle.labels_continue,Function.comp_def]
        exact fresh_bind _ _ (fun a => ih
          (OwfCommit.V19SourceInstrument.continues (OwfCommit.V19SourceInstrument.raw a.1))
          (Fin.tail tape) i j a.2)

omit [Nonempty (Fin seeds)] in
private theorem select_atom (site : Fin sites) (hit : Fin indices → Bool)
    (μ : PMF (Result (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints))) (e : Fin estimates) (g : Fin seeds) (w : Fin d) :
    (μ.map (OwfCommit.V19CHVSharedTerminal.selectLast R site hit)) (some (e,g,w)) =
      if R.accepted w && hit (R.index site w) then
        (μ.map early) (some (e,g,w)) + (μ.map late) (some (e,g,w)) else 0 := by
  let pass : Fin estimates × Fin seeds × Fin d → Bool := fun p =>
    R.accepted p.2.2 && hit (R.index site p.2.2)
  let out := some (e,g,w)
  have filter (a : Last (d := d) (estimates := estimates) (seeds := seeds)) :
      out = a.filter pass ↔ pass (e,g,w) = true ∧ out = a := by
    constructor
    · intro eq
      have h := Option.filter_eq_some_iff.mp eq.symm
      exact ⟨h.2,h.1.symm⟩
    · rintro ⟨test,eq⟩
      exact (Option.filter_eq_some_iff.mpr ⟨eq.symm,test⟩).symm
  change _ = if pass (e,g,w) then _ else _
  by_cases yes : pass (e,g,w) = true
  · rw [ite_eq_left yes,PMF.map_apply,PMF.map_apply,PMF.map_apply,← ENNReal.tsum_add]
    apply tsum_congr
    intro q
    rcases q with _ | ⟨⟨a,l⟩ | s⟩
    · simp [OwfCommit.V19CHVSharedTerminal.selectLast,early,late]
    · have criterion : some (e,g,w) =
          OwfCommit.V19CHVSharedTerminal.selectLast R site hit (some (.inl (a,l))) ↔ some (e,g,w) = l :=
        (filter l).trans (by simp only [yes,true_and,out])
      by_cases same : some (e,g,w) = l
      · simp only [ite_eq_left (criterion.mpr same),early,late,Option.some_ne_none,ite_false,
          zero_add]
        exact (ite_eq_left same).symm
      · simp only [ite_eq_right (criterion.not.mpr same),early,late,Option.some_ne_none,ite_false,
          zero_add]
        exact (ite_eq_right same).symm
    · have criterion : some (e,g,w) =
          OwfCommit.V19CHVSharedTerminal.selectLast R site hit (some (.inr s)) ↔ some (e,g,w) = s :=
        (filter s).trans (by simp only [yes,true_and,out])
      by_cases same : some (e,g,w) = s
      · simp only [ite_eq_left (criterion.mpr same),early,late,Option.some_ne_none,ite_false,
          add_zero]
        exact (ite_eq_left same).symm
      · simp only [ite_eq_right (criterion.not.mpr same),early,late,Option.some_ne_none,ite_false,
          add_zero]
        exact (ite_eq_right same).symm
  · rw [ite_eq_right yes,PMF.map_apply]
    refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) fun q => ?_).trans (by simp)
    rcases q with _ | ⟨⟨a,l⟩ | s⟩
    · simp [OwfCommit.V19CHVSharedTerminal.selectLast]
    · have no : some (e,g,w) ≠
          OwfCommit.V19CHVSharedTerminal.selectLast R site hit (some (.inl (a,l))) :=
        fun eq => yes ((filter l).mp eq).1
      rw [ite_eq_right no]
    · have no : some (e,g,w) ≠
          OwfCommit.V19CHVSharedTerminal.selectLast R site hit (some (.inr s)) :=
        fun eq => yes ((filter s).mp eq).1
      rw [ite_eq_right no]

/-- The returned seed is uniform at any fixed accepted readout, on any
input state to the ready oracle. Previous recorder cycles and the
first repair may use their own seeds arbitrarily. -/
theorem checked_uniform (site : Fin sites) (hit : Fin indices → Bool) (alive : Bool)
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) (ρ : State d) :
    Uniform (labels (checkedProgram R site hit alive tape i j) ρ) := by
  rw [checkedProgram,OwfCommit.V19CHVJointOracle.labels_report]
  intro e w g g'
  have h := terminal_uniform R hit alive tape i j ρ
  rw [select_atom R site hit,select_atom R site hit,h.1 e w g g',h.2 e w g g']

end Native

section Decode

variable {d estimates seeds : ℕ} [Nonempty (Fin seeds)] {X : Type}

/-- Return a fresh seed alongside a live decoded witness, with abort
retained as an explicit outcome. -/
def attach : Option X → PMF (Option (X × Fin seeds))
  | none => PMF.pure none
  | some x => (PMF.uniformOfFintype (Fin seeds)).map (fun g => some (x,g))

private theorem seed_average (μ : PMF (Final d estimates seeds)) (fresh : Uniform μ)
    (e : Fin estimates) (w : Fin d) (g : Fin seeds) :
    μ (some (e,g,w)) = (PMF.uniformOfFintype (Fin seeds) g) * ∑ a : Fin seeds, μ (some (e,a,w)) := by
  have positive : 0 < seeds := Fintype.card_fin seeds ▸ Fintype.card_pos
  have nonzero : (seeds : ℝ≥0∞) ≠ 0 := by exact_mod_cast positive.ne'
  simp_rw [fun a : Fin seeds => fresh e w a g]
  rw [PMF.uniformOfFintype_apply,Fintype.card_fin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel nonzero (ENNReal.natCast_ne_top _),one_mul]

theorem decoded_atom (μ : PMF (Final d estimates seeds)) (fresh : Uniform μ)
    (decode : Fin d → X) (x : X) (g : Fin seeds) :
    (μ.map (Option.map fun q => (decode q.2.2,q.2.1))) (some (x,g)) =
      (PMF.uniformOfFintype (Fin seeds) g) * (μ.map (Option.map fun q => decode q.2.2)) (some x) := by
  simp only [PMF.map_apply,tsum_fintype,Fintype.sum_option,Option.map_none,reduceCtorEq,ite_false,zero_add,
    Option.map_some,Option.some.injEq,Prod.mk.injEq,Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm,Finset.sum_comm (f := fun (a : Fin seeds) (w : Fin d) =>
    if x = decode w then μ (some (e,a,w)) else 0),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases eq : x = decode w
  · simp only [eq,true_and,ite_true]
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g)]
    · simp only [ite_true]
      exact seed_average μ fresh e w g
    · intro a _ ne
      simp only [ite_eq_right (Ne.symm ne)]
  · simp only [ite_eq_right eq,Finset.sum_const_zero,mul_zero]
    exact Finset.sum_eq_zero (fun _ _ => ite_eq_right fun h => eq h.1)

private theorem map_none {A B : Type} (μ : PMF (Option A)) (f : A → B) :
    (μ.map (Option.map f)) none = μ none := by
  rw [PMF.map_apply,tsum_eq_single none]
  · simp
  · intro a ne
    cases a <;> simp_all

/-- Exact own-seed freshness including the original abort mass. This
holds under every deterministic decoder of the returned native basis. -/
theorem decoded_law (μ : PMF (Final d estimates seeds)) (fresh : Uniform μ) (decode : Fin d → X) :
    μ.map (Option.map (fun q => (decode q.2.2,q.2.1))) =
      (μ.map (Option.map (fun q => decode q.2.2))).bind attach := by
  ext q
  rcases q with _ | ⟨x,g⟩
  · rw [map_none,PMF.bind_apply,tsum_eq_single none,map_none]
    · simp [attach,PMF.pure_apply]
    · intro a ne
      cases a with
      | none => contradiction
      | some a => simp [attach,PMF.map_apply]
  · rw [decoded_atom μ fresh decode x g,PMF.bind_apply,tsum_eq_single (some x)]
    · rw [attach,OwfCommit.V19SourceInstrument.map_apply_injective _ _ (fun a b eq =>
        (Prod.mk.inj (Option.some.inj eq)).2),mul_comm]
    · intro a ne
      cases a with
      | none => simp [attach,PMF.pure_apply]
      | some a =>
        rw [attach,PMF.map_apply]
        have different : x ≠ a := fun same => ne (congrArg some same.symm)
        simp [different]

end Decode

section Ready

open NativeIHSource InteractiveHashing
open private OwfCommit.V19CHVJointOracle.readyOperations from V19CHVJointOracle

variable {Θ S : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}
  (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)
  [Nonempty (Fin seeds)] (control : P.Control) (τ : PublicTranscript m k)
  (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
    (indices := indices) P.format control.1)

theorem ready_uniform (target : Bits (k+m)) (ρ : State d) :
    Uniform (labels (readyChecked P control τ B target) ρ) :=
  checked_uniform (OwfCommit.V19CHVJointOracle.readyOperations P control τ B) control.2.site
    (fun z => decide (lookupIndex P.index τ z = target)) B.start.alive
    control.2.schedule control.2.slots.1 control.2.slots.2 ρ

theorem ready_decoded_law {X : Type} (target : Bits (k+m)) (ρ : State d) (decode : Fin d → X) :
    let μ := labels (readyChecked P control τ B target) ρ
    μ.map (Option.map (fun q => (decode q.2.2,q.2.1))) =
      (μ.map (Option.map (fun q => decode q.2.2))).bind attach :=
  decoded_law _ (ready_uniform P control τ B target ρ) decode

end Ready
end
end OwfCommit.V19CHVNativeFresh
