import OwfCommit.Recording.RecorderMarginals

/-!
# Physical readout of the stopped source trial

The fine record of the common padded unitary is classical. Private basis and
Kraus coordinates are summed out before comparison to the root probe.
-/

namespace OwfCommit.SourceRootReadout

open ClassicalInteraction InstrumentComposition Matrix ProverInstruments
open RecorderInstrument RecorderMarginals SourceStopExecution
open scoped Classical ComplexOrder ENNReal Kronecker

noncomputable section

variable {Y : Type} [Fintype Y] {d r : ℕ}

abbrev Padded (I : Instrument Y d) := d + d * InstrumentDilation.workspace I

def output (I : Instrument Y d) (ρ : JointOperator d r) : JointOperator (Padded I) r :=
  let V := ((paddedGate I).val * paddedInput I) ⊗ₖ (1 : Operator r)
  V * ρ * Vᴴ

private def recordRow (I : Instrument Y d) (p : Fin d) (a : InstrumentDilation.Record I) :
    Fin (Padded I) :=
  finSumFinEquiv (.inr (InstrumentDilation.coordinate I (p, a)))

@[simp] private theorem recordRow_label (I : Instrument Y d) (p : Fin d)
    (a : InstrumentDilation.Record I) : paddedRecord I (recordRow I p a) = a := by
  simp only [recordRow, paddedRecord, Equiv.symm_apply_apply]

private theorem recover_trace (I : Instrument Y d) (y : Y) (σ : JointOperator (Padded I) r) :
    (paddedRecover I y σ).trace.re = ∑ k : Fin (I.rank y), ∑ p : Fin d, ∑ u : Fin r,
      (σ (recordRow I p (some ⟨y,k⟩), u) (recordRow I p (some ⟨y,k⟩), u)).re := by
  simp only [paddedRecover, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.submatrix_apply, recordRow]
    using (Fintype.sum_prod_type (fun q : Fin d × Fin r =>
      (σ (recordRow I q.1 (some ⟨y,k⟩), q.2) (recordRow I q.1 (some ⟨y,k⟩), q.2)).re))

/-- The event measured on the padded output gives the root instrument's
event mass, with arbitrary subnormalized input and arbitrary reference. -/
theorem padded_event (I : Instrument Y d) (ρ : JointOperator d r) (test : Y → Prop) :
    (∑ p : Fin (Padded I) × Fin r,
      if (paddedRecord I p.1).elim False (fun a => test a.1) then (output I ρ p p).re else 0) =
      eventMass I ρ test := by
  classical
  let weight (i : Fin (Padded I)) := ∑ u : Fin r,
    if (paddedRecord I i).elim False (fun a => test a.1) then (output I ρ (i,u) (i,u)).re else 0
  rw [Fintype.sum_prod_type]
  change (∑ i, weight i) = _
  let rows : Fin d ⊕ Fin (d * InstrumentDilation.workspace I) ≃ Fin (Padded I) := finSumFinEquiv
  rw [← rows.sum_comp weight, Fintype.sum_sum_type]
  have input_zero (i : Fin d) : weight (rows (.inl i)) = 0 := by
    simp [weight, rows, paddedRecord]
  simp only [input_zero, Finset.sum_const_zero, zero_add]
  rw [← (InstrumentDilation.coordinate I).sum_comp (fun i => weight (rows (.inr i)))]
  rw [Fintype.sum_prod_type_right' (fun p a => weight (rows (.inr (InstrumentDilation.coordinate I (p,a)))))]
  change (∑ a : InstrumentDilation.Record I, ∑ p, weight (recordRow I p a)) = _
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [weight, recordRow_label, Option.elim, ite_false, Finset.sum_const_zero, zero_add, eventMass]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : test y
  · simp only [h, ite_true]
    rw [← recover_trace, output, paddedRecover_gate]
  · simp [h]

def initialBlock (I : Instrument Y d) (ρ : Operator d) : Operator (Padded I) :=
  paddedInput I * ρ * (paddedInput I)ᴴ

def unitReference (ρ : Operator d) : JointOperator d 1 :=
  ρ.submatrix Prod.fst Prod.fst

private theorem unit_reference_entry (u v : Fin 1) : (1 : Operator 1) u v = 1 := by
  rw [Subsingleton.elim v u, Matrix.one_apply_eq]

theorem output_unitReference (I : Instrument Y d) (ρ : Operator d)
    (p q : Fin (Padded I)) (u v : Fin 1) :
    output I (unitReference ρ) (p,u) (q,v) =
      (((paddedGate I).val) * initialBlock I ρ * ((paddedGate I).val)ᴴ) p q := by
  let U := (paddedGate I).val
  let J := U * paddedInput I
  have h : output I (unitReference ρ) (p,u) (q,v) = (J * ρ * Jᴴ) p q := by
    change ((J ⊗ₖ (1 : Operator 1)) * unitReference ρ * (J ⊗ₖ (1 : Operator 1))ᴴ)
      (p,u) (q,v) = _
    simp only [unitReference, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.kronecker_apply, unit_reference_entry, mul_one, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [h]
  simp only [J, U, initialBlock, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Event comparison only uses the public label on a contributing basis row. -/
theorem basis_event (I : Instrument Y d) (ρ : Operator d) (miss : Fin (Padded I) → Prop)
    (test : Y → Prop)
    (labels : ∀ j, miss j ↔ (paddedRecord I j).elim False (fun a => test a.1)) :
    (∑ j, if miss j then
      ((((paddedGate I).val) * initialBlock I ρ * ((paddedGate I).val)ᴴ) j j).re else 0) =
      eventMass I (unitReference ρ) test := by
  rw [← padded_event I (unitReference ρ) test, Fintype.sum_prod_type]
  simp_rw [output_unitReference, Fintype.sum_unique]
  exact Finset.sum_congr rfl (fun j _ => if_congr (labels j) rfl rfl)

private theorem eventProb_some {Q : Type} [Fintype Q] (μ : PMF Q) (E : Option Q → Prop) :
    eventProb (μ.map some) E = eventProb μ (E ∘ some) := by
  let f (o : Option Q) : Bool := decide (E o)
  have h : eventProb (μ.map some) E = (((μ.map some).map f) true).toReal := by
    simpa only [f, decide_eq_true_eq] using eventProb_apply (μ.map some) f
  rw [h, PMF.map_comp, ← eventProb_apply]
  simp only [Function.comp_def, f, decide_eq_true_eq]

private theorem eventProb_bind {Q A : Type} [Fintype Q] [Fintype A]
    (μ : PMF Q) (ν : Q → PMF A) (test : A → Prop) :
    eventProb (μ.bind ν) test = ∑ q, (μ q).toReal * eventProb (ν q) test := by
  let f (a : A) : Bool := decide (test a)
  have h (p : PMF A) : eventProb p test = (p.map f true).toReal := by
    simpa only [f, decide_eq_true_eq] using eventProb_apply p f
  simp_rw [h, PMF.map_bind]
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top (μ.apply_ne_top i) (((ν i).map f).apply_ne_top true))]
  simp only [ENNReal.toReal_mul]

private theorem eventProb_pure_false {A : Type} [Fintype A] (a : A) (test : A → Prop)
    (h : ¬ test a) : eventProb (PMF.pure a) test = 0 := by
  rw [eventProb, Finset.sum_eq_single a]
  · simp [h]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

private theorem fresh_after_estimate {estimates sites padded seeds indices fingerprints : ℕ}
    {Image : Type}
    (R : Recorder.Operations sites padded d estimates seeds indices fingerprints Image)
    (s : Recorder.Memory d) (alive : s.alive = true) (event : Option (Fin d) → Prop)
    (abort : ¬ event none) :
    eventProb (R.fresh s) event = ∑ e : Fin estimates,
      (Quantum.law R.estimate s.state (some e)).toReal *
        eventProb (Quantum.basis (Quantum.rotate R.lookahead
          (Quantum.posterior R.estimate s.state (some e)))) (event ∘ some) := by
  rw [Recorder.Operations.fresh]
  simp only [alive, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [eventProb_bind, Fintype.sum_option]
  simp only [eventProb_pure_false none event abort, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun e _ => by
    rw [eventProb_some]
    rfl

private theorem eventMass_thenBranch {E O : Type} [Fintype E] [Fintype O]
    (I : Instrument E d) (next : E → Instrument O d) (ρ : JointOperator d r) (test : O → Prop) :
    eventMass (thenBranch I next) ρ test = ∑ e, eventMass (next e) (I.branch e ρ) test := by
  simp only [eventMass, thenBranch_branch, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => by
    by_cases h : test o <;> simp [h]

def stopProbe {E : Type} [Fintype E] (estimate : Instrument (Option E) d) (I : Instrument Y d) :
    Instrument (Option Y) d := thenBranch estimate fun
  | none => sample (PMF.pure none) d
  | some _ => readout I some

theorem stopProbe_event {E : Type} [Fintype E] (estimate : Instrument (Option E) d)
    (I : Instrument Y d) (ρ : JointOperator d r) (test : Y → Prop) :
    eventMass (stopProbe estimate I) ρ (Option.elim · False test) =
      ∑ e : E, eventMass I (estimate.branch (some e) ρ) test := by
  rw [stopProbe, eventMass_thenBranch, Fintype.sum_option]
  have abort : eventMass (sample (PMF.pure (none : Option Y)) d) (estimate.branch none ρ)
      (Option.elim · False test) = 0 := by
    unfold eventMass
    rw [Fintype.sum_option, Finset.sum_eq_zero]
    · simp
    · intro a _
      by_cases ha : test a <;> simp [ha, sample_branch, PMF.pure_apply]
  rw [abort, zero_add]
  exact Finset.sum_congr rfl fun _ _ => eventMass_readout I some _ _

def branchOperator (I : Instrument Y d) (y : Y) (ρ : Operator d) : Operator d :=
  ∑ k, I.kraus y k * ρ * (I.kraus y k)ᴴ

theorem unitReference_branch (I : Instrument Y d) (y : Y) (ρ : Operator d) :
    I.branch y (unitReference ρ) = unitReference (branchOperator I y ρ) := by
  have entry (K : Operator d) (i j : Fin d) (u v : Fin 1) :
      extendReference d 1 K (i,u) (j,v) = K i j := by
    change (K ⊗ₖ (1 : Operator 1)) (i,u) (j,v) = _
    rw [Matrix.kronecker_apply, unit_reference_entry, mul_one]
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  simp only [Instrument.branch, unitReference, branchOperator, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, entry]

/-- Partial trace over the untouched reference, with no normalization. -/
def reduced (ρ : JointOperator d r) : Operator d :=
  ∑ u : Fin r, ρ.submatrix (fun i => (i,u)) (fun i => (i,u))

theorem reduced_pos (ρ : JointOperator d r) (positive : ρ.PosSemidef) : (reduced ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => positive.submatrix _

private theorem trace_unitReference (ρ : Operator d) : (unitReference ρ).trace = ρ.trace := by
  simp only [unitReference, Matrix.trace, Matrix.diag, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Fintype.sum_unique]

private theorem trace_extended_mul (K : Operator d) (ρ : JointOperator d r) :
    (extendReference d r K * ρ).trace = (K * reduced ρ).trace := by
  have entry (i j : Fin d) (u v : Fin r) :
      extendReference d r K (i,u) (j,v) = if u = v then K i j else 0 := by
    change (K ⊗ₖ (1 : Operator r)) (i,u) (j,v) = _
    rw [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [reduced, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    entry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.sum_apply, Matrix.submatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem extend_gram (K : Operator d) :
    (extendReference d r K)ᴴ * extendReference d r K = extendReference d r (Kᴴ * K) := by
  change (K ⊗ₖ (1 : Operator r))ᴴ * (K ⊗ₖ (1 : Operator r)) = (Kᴴ * K) ⊗ₖ (1 : Operator r)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Any local instrument has the same branch trace with its reference
    retained or with the input reference traced out. -/
theorem branch_trace_reduced (I : Instrument Y d) (y : Y) (ρ : JointOperator d r) :
    (I.branch y ρ).trace = (I.branch y (unitReference (reduced ρ))).trace := by
  rw [unitReference_branch, trace_unitReference]
  simp only [Instrument.branch, branchOperator, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let K := I.kraus y k
  change (extendReference d r K * ρ * (extendReference d r K)ᴴ).trace =
    (K * reduced ρ * Kᴴ).trace
  calc
    _ = ((extendReference d r K)ᴴ * extendReference d r K * ρ).trace := Matrix.trace_mul_cycle _ _ _
    _ = (Kᴴ * K * reduced ρ).trace := by rw [extend_gram, trace_extended_mul]
    _ = _ := (Matrix.trace_mul_cycle _ _ _).symm

theorem eventMass_reduced (I : Instrument Y d) (ρ : JointOperator d r) (test : Y → Prop) :
    eventMass I ρ test = eventMass I (unitReference (reduced ρ)) test := by
  simp only [eventMass, branch_trace_reduced I _ ρ]

private theorem weighted_basis (I : Instrument Y d) (ρ : State d) (y : Y)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (test : Fin d → Prop) :
    (Quantum.law I ρ y).toReal *
        eventProb (Quantum.basis (Quantum.rotate U (Quantum.posterior I ρ y))) test =
      ∑ j, if test j then ((U.val * branchOperator I y ρ.density * U.valᴴ) j j).re else 0 := by
  let σ := Quantum.rotate U (Quantum.posterior I ρ y)
  have real (j : Fin d) : (Quantum.basis σ j).toReal = (σ.density j j).re := by
    rw [Quantum.basis_apply, ENNReal.toReal_ofReal]
    exact (Complex.nonneg_iff.mp (σ.positive.diag_nonneg (i := j))).1
  rw [eventProb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : test j
  · simp only [hj, ite_true]
    change (Quantum.law I ρ y).toReal * (Quantum.basis σ j).toReal = _
    rw [real]
    have h : (Quantum.law I ρ y).toReal • σ.density = U.val * branchOperator I y ρ.density * U.valᴴ := by
      change (Quantum.law I ρ y).toReal • (U.val * (Quantum.posterior I ρ y).density * U.valᴴ) = _
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, Quantum.posterior_weight]
      rfl
    have entry := congrArg (fun ν : Operator d => (ν j j).re) h
    simpa only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using entry
  · simp [hj]

open Recorder in
/-- The common padded gate, estimate branch matrices, and label layout suffice
to identify a fresh stopped test with a fine root probe. The source state
can be kept in the full padded workspace across all earlier repairs. -/
theorem fresh_event {estimates sites padded seeds indices fingerprints : ℕ} {Image : Type}
    (I : Instrument Y d) (E : Instrument (Option (Fin estimates)) d)
    (R : Operations sites padded (Padded I) estimates seeds indices fingerprints Image)
    (s : Memory (Padded I)) (alive : s.alive = true) (ρ : Operator d)
    (gate : R.lookahead = paddedGate I)
    (estimate : ∀ e : Fin estimates,
      branchOperator R.estimate (some e) s.state.density =
        initialBlock I (branchOperator E (some e) ρ))
    (miss : Option (Fin (Padded I)) → Prop) (test : Y → Prop) (abort : ¬ miss none)
    (labels : ∀ j, miss (some j) ↔ (paddedRecord I j).elim False (fun a => test a.1)) :
    eventProb (R.fresh s) miss = eventMass (stopProbe E I) (unitReference ρ) (Option.elim · False test) := by
  rw [fresh_after_estimate R s alive miss abort, stopProbe_event]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [weighted_basis, gate, estimate e, unitReference_branch]
  exact basis_event I _ (miss ∘ some) test labels

/-- A Kraus gate that preserves the initialized workspace can be run on
either the original root register or the padded source register. -/
theorem branchOperator_initialized {O : Type} [Fintype O] (I : Instrument Y d)
    (E : Instrument O d) (F : Instrument O (Padded I)) (y : O) (ρ : Operator d)
    (index : Fin (E.rank y) ≃ Fin (F.rank y))
    (gate : ∀ k, F.kraus y (index k) * paddedInput I = paddedInput I * E.kraus y k) :
    branchOperator F y (initialBlock I ρ) = initialBlock I (branchOperator E y ρ) := by
  simp only [branchOperator, initialBlock, Matrix.mul_sum, Matrix.sum_mul]
  rw [← index.sum_comp (fun k => F.kraus y k * (paddedInput I * ρ * (paddedInput I)ᴴ) * (F.kraus y k)ᴴ)]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (F.kraus y (index k) * paddedInput I) * ρ * (F.kraus y (index k) * paddedInput I)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [gate]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

def terminalProbe {E : Type} [Fintype E] (estimate : Instrument (Option E) d)
    (I : Instrument Y d) (alive : Bool) : Instrument (Option Y) d :=
  if alive then stopProbe estimate I else sample (PMF.pure none) d

/-- Classical readout commutes with a chronological instrument composition
    at the level of its completely positive branches. -/
theorem readout_thenBranch {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (first : Instrument A d) (next : A → Instrument B d) (label : B → C)
    (y : C) (ρ : JointOperator d r) :
    (readout (thenBranch first next) label).branch y ρ =
      ∑ a, (readout (next a) label).branch y (first.branch a ρ) := by
  simp only [readout_branch, thenBranch_branch]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : label b = y <;> simp [h]

theorem terminalProbe_none {E : Type} [Fintype E] (estimate : Instrument (Option E) d)
    (I : Instrument Y d) (alive : Bool) (ρ : JointOperator d r) :
    (terminalProbe estimate I alive).branch none ρ = if alive then estimate.branch none ρ else ρ := by
  cases alive
  · simp [terminalProbe, sample_branch, PMF.pure_apply]
  · simp [terminalProbe, stopProbe, thenBranch_branch, Fintype.sum_option, readout_branch,
      sample_branch, PMF.pure_apply]

theorem terminalProbe_some {E : Type} [Fintype E] (estimate : Instrument (Option E) d)
    (I : Instrument Y d) (alive : Bool) (ρ : JointOperator d r) (y : Y) :
    (terminalProbe estimate I alive).branch (some y) ρ =
      if alive then ∑ e : E, I.branch y (estimate.branch (some e) ρ) else 0 := by
  cases alive
  · simp [terminalProbe, sample_branch, PMF.pure_apply]
  · simp only [terminalProbe, ite_true, stopProbe, thenBranch_branch, Fintype.sum_option,
      readout_branch, sample_branch, PMF.pure_apply, Option.some_ne_none, ite_false,
      ENNReal.toReal_zero, zero_smul, zero_add, Option.some.injEq]
    exact Finset.sum_congr rfl fun _ _ => by simp

/-- A tagged probe built by the same estimate and outcome-dependent
    continuation has the same CP branches after discarding the tag. -/
theorem terminalProbe_of_thenBranch {E O : Type} [Fintype E] [Fintype O]
    (I : Instrument Y d) (estimate : Instrument (Option E) d)
    (next : Option E → Instrument O d) (label : O → Option Y) (ρ : JointOperator d r)
    (aborted : ∀ y, (readout (next none) label).branch y (estimate.branch none ρ) =
      if y = none then estimate.branch none ρ else 0)
    (verified : ∀ (e : E) y, (readout (next (some e)) label).branch y (estimate.branch (some e) ρ) =
      y.elim 0 (fun b => I.branch b (estimate.branch (some e) ρ)))
    (y : Option Y) :
    (readout (thenBranch estimate next) label).branch y ρ =
      (terminalProbe estimate I true).branch y ρ := by
  rw [readout_thenBranch, Fintype.sum_option, aborted]
  cases y with
  | none => simp only [ite_true, terminalProbe_none, verified, Option.elim, Finset.sum_const_zero, add_zero]
  | some y => simp only [Option.some_ne_none, ite_false, terminalProbe_some, ite_true, verified, Option.elim, zero_add]

private theorem halted_event (ρ : JointOperator d r) (test : Y → Prop) :
    eventMass (sample (PMF.pure (none : Option Y)) d) ρ (Option.elim · False test) = 0 := by
  unfold eventMass
  rw [Fintype.sum_option, Finset.sum_eq_zero]
  · simp
  · intro y _
    by_cases h : test y <;> simp [h, sample_branch, PMF.pure_apply]

open Recorder in
private theorem terminal_event {estimates sites padded seeds indices fingerprints : ℕ} {Image : Type}
    (I : Instrument Y d) (E : Instrument (Option (Fin estimates)) d)
    (R : Operations sites padded (Padded I) estimates seeds indices fingerprints Image)
    (s : Memory (Padded I)) (ρ : Operator d) (gate : R.lookahead = paddedGate I)
    (estimate : s.alive = true → ∀ e : Fin estimates,
      branchOperator R.estimate (some e) s.state.density =
        initialBlock I (branchOperator E (some e) ρ))
    (miss : Option (Fin (Padded I)) → Prop) (test : Y → Prop) (abort : ¬ miss none)
    (layout : ∀ j, miss (some j) ↔ (paddedRecord I j).elim False (fun a => test a.1)) :
    eventMass (terminalProbe E I s.alive) (unitReference ρ) (Option.elim · False test) =
      eventProb (R.fresh s) miss := by
  cases h : s.alive
  · simp only [terminalProbe, Bool.false_eq_true, ite_false]
    rw [halted_event, Recorder.Operations.fresh]
    simpa only [h, Bool.not_false, ite_true] using (eventProb_pure_false none miss abort).symm
  · simp only [terminalProbe, ite_true]
    exact (fresh_event I E R s h ρ gate (estimate h) miss test abort layout).symm

open Recorder in
/-- Project the actual root output to its fine label. A checkpoint that has
already halted contributes zero on both sides. -/
theorem fresh_event_readout {estimates sites padded seeds indices fingerprints : ℕ}
    {Image O : Type} [Fintype O]
    (I : Instrument Y d) (E : Instrument (Option (Fin estimates)) d)
    (R : Operations sites padded (Padded I) estimates seeds indices fingerprints Image)
    (s : Memory (Padded I)) (ρ : Operator d) (probe : Instrument O d) (label : O → Option Y)
    (physical : ∀ y, (readout probe label).branch y (unitReference ρ) =
      (terminalProbe E I s.alive).branch y (unitReference ρ))
    (gate : R.lookahead = paddedGate I)
    (estimate : s.alive = true → ∀ e : Fin estimates,
      branchOperator R.estimate (some e) s.state.density =
        initialBlock I (branchOperator E (some e) ρ))
    (miss : Option (Fin (Padded I)) → Prop) (test : Y → Prop) (abort : ¬ miss none)
    (layout : ∀ j, miss (some j) ↔ (paddedRecord I j).elim False (fun a => test a.1)) :
    eventMass probe (unitReference ρ) ((Option.elim · False test) ∘ label) =
      eventProb (R.fresh s) miss := by
  rw [← eventMass_readout probe label,
    eventMass_congr_trace _ _ _ (fun y => congrArg Matrix.trace (physical y))]
  exact terminal_event I E R s ρ gate estimate miss test abort layout

open Recorder in
/-- The same terminal comparison keeps the root's untouched reference,
    including any entanglement with the private register. -/
theorem fresh_event_readout_joint {estimates sites padded seeds indices fingerprints : ℕ}
    {Image O : Type} [Fintype O]
    (I : Instrument Y d) (E : Instrument (Option (Fin estimates)) d)
    (R : Operations sites padded (Padded I) estimates seeds indices fingerprints Image)
    (s : Memory (Padded I)) (ρ : JointOperator d r) (probe : Instrument O d) (label : O → Option Y)
    (physical : ∀ y, (readout probe label).branch y ρ = (terminalProbe E I s.alive).branch y ρ)
    (gate : R.lookahead = paddedGate I)
    (estimate : s.alive = true → ∀ e : Fin estimates,
      branchOperator R.estimate (some e) s.state.density =
        initialBlock I (branchOperator E (some e) (reduced ρ)))
    (miss : Option (Fin (Padded I)) → Prop) (test : Y → Prop) (abort : ¬ miss none)
    (layout : ∀ j, miss (some j) ↔ (paddedRecord I j).elim False (fun a => test a.1)) :
    eventMass probe ρ ((Option.elim · False test) ∘ label) = eventProb (R.fresh s) miss := by
  rw [← eventMass_readout probe label,
    eventMass_congr_trace _ _ _ (fun y => congrArg Matrix.trace (physical y)), eventMass_reduced]
  exact terminal_event I E R s (reduced ρ) gate estimate miss test abort layout

section Recorded

open Recorder

variable {estimates sites padded seeds indices fingerprints T : ℕ} {Image : Type}
variable (I : Instrument Y d)
variable (R : Operations sites padded (Padded I) estimates seeds indices fingerprints Image)

/-- A common public label suffices to compare a heavy-missing event. The
representative is only used to evaluate the public index and heavy flag. -/
structure RecordLayout (represent : Y → Option (Fin (Padded I))) : Prop where
  blank : ∀ j, paddedRecord I j = none → R.accepted j = false
  accepted : ∀ j a, paddedRecord I j = some a → R.accepted j = (represent a.1).any R.accepted
  index : ∀ i j a k, paddedRecord I j = some a → represent a.1 = some k → R.index i j = R.index i k
  heavy : ∀ i j a k, paddedRecord I j = some a → represent a.1 = some k →
    (R.image i j ∈ R.heavy i (R.index i j) ↔ R.image i k ∈ R.heavy i (R.index i k))

theorem RecordLayout.missed {represent : Y → Option (Fin (Padded I))}
    (L : RecordLayout I R represent) (i : Fin sites) (saved : Option ℕ) (j : Fin (Padded I)) :
    R.missed i saved (some j) ↔ (paddedRecord I j).elim False (fun a => R.missed i saved (represent a.1)) := by
  cases h : paddedRecord I j with
  | none => simp [Operations.missed, L.blank j h]
  | some a =>
    have accept := L.accepted j a h
    cases h' : represent a.1 with
    | none => simp [h'] at accept; simp [Operations.missed, h', accept]
    | some k =>
      simp [h'] at accept
      simp only [Option.elim, h', Operations.missed, accept]
      rw [L.heavy i j a k h h', L.index i j a k h h']

variable [Nonempty (Fin seeds)]

private theorem recorded_label_event {O : Type} (s : Memory (Padded I)) (label : O → Option Y)
    (represent : Y → Option (Fin (Padded I)))
    (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded)
    (i : Fin sites) :
    let p := R.kernel.logged.before (s,[]) x.1 x.2 t
    (recordedLeafTest R s).miss (decodeRecorded R fun o => (label o).bind represent) (t,x) i =
      (Option.elim · False (fun y => R.missed i (R.kernel.savedLog p.2 i) (represent y))) ∘ label := by
  intro p
  funext o
  apply propext
  rw [recordedLeafTest_miss]
  change R.missed i (R.kernel.savedLog p.2 i) ((label o).bind represent) ↔
    (label o).elim False (fun y => R.missed i (R.kernel.savedLog p.2 i) (represent y))
  cases label o <;> rfl

/-- The local premise of `freshMissAt_recorded` follows from the physical
root prefix and public layout. The earlier positive record is taken from the
same executed source history in both events. -/
theorem recorded_terminal_event {O : Type} [Fintype O] (E : Instrument (Option (Fin estimates)) d)
    (s : Memory (Padded I)) (ρ : Operator d) (probe : Instrument O d)
    (label : O → Option Y) (represent : Y → Option (Fin (Padded I)))
    (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded)
    (i : Fin sites)
    (gate : R.lookahead = paddedGate I) (layout : RecordLayout I R represent)
    (physical : ∀ y, (readout probe label).branch y (unitReference ρ) =
      (terminalProbe E I (R.kernel.logged.before (s,[]) x.1 x.2 t).1.alive).branch y (unitReference ρ))
    (estimate : let m := (R.kernel.logged.before (s,[]) x.1 x.2 t).1
      m.alive = true → ∀ e : Fin estimates, branchOperator R.estimate (some e) m.state.density =
        initialBlock I (branchOperator E (some e) ρ)) :
    let p := R.kernel.logged.before (s,[]) x.1 x.2 t
    eventMass probe (unitReference ρ)
      ((recordedLeafTest R s).miss (decodeRecorded R fun o => (label o).bind represent) (t,x) i) =
        eventProb (R.fresh p.1) (R.missed i (R.kernel.savedLog p.2 i)) := by
  intro p
  let saved := R.kernel.savedLog p.2 i
  let test (y : Y) := R.missed i saved (represent y)
  rw [recorded_label_event I R s label represent t x i]
  exact fresh_event_readout I E R p.1 ρ probe label physical gate estimate (R.missed i saved) test
    (by simp [Operations.missed]) (layout.missed I R i saved)

/-- Terminal checkpoint comparison when the root experiment retains a
    spectator reference. Tracing it out is used only to compute the event. -/
theorem recorded_terminal_event_joint {O : Type} [Fintype O] (E : Instrument (Option (Fin estimates)) d)
    (s : Memory (Padded I)) (ρ : JointOperator d r) (probe : Instrument O d)
    (label : O → Option Y) (represent : Y → Option (Fin (Padded I)))
    (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded)
    (i : Fin sites)
    (gate : R.lookahead = paddedGate I) (layout : RecordLayout I R represent)
    (physical : ∀ y, (readout probe label).branch y ρ =
      (terminalProbe E I (R.kernel.logged.before (s,[]) x.1 x.2 t).1.alive).branch y ρ)
    (estimate : let m := (R.kernel.logged.before (s,[]) x.1 x.2 t).1
      m.alive = true → ∀ e : Fin estimates, branchOperator R.estimate (some e) m.state.density =
        initialBlock I (branchOperator E (some e) (reduced ρ))) :
    let p := R.kernel.logged.before (s,[]) x.1 x.2 t
    eventMass probe ρ ((recordedLeafTest R s).miss (decodeRecorded R fun o => (label o).bind represent) (t,x) i) =
      eventProb (R.fresh p.1) (R.missed i (R.kernel.savedLog p.2 i)) := by
  intro p
  let saved := R.kernel.savedLog p.2 i
  let test (y : Y) := R.missed i saved (represent y)
  rw [recorded_label_event I R s label represent t x i]
  exact fresh_event_readout_joint I E R p.1 ρ probe label physical gate estimate (R.missed i saved) test
    (by simp [Operations.missed]) (layout.missed I R i saved)

end Recorded

end
end OwfCommit.SourceRootReadout
