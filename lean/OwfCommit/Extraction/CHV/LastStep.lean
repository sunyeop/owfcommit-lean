import OwfCommit.Extraction.CHV.SharedTerminal
import OwfCommit.Binding.CausalIH

/-! Coarse quantum readout and success comparison at the last oracle call.
The comparison holds at any supplied state, and hence under an arbitrary
distribution of preceding CHV strategies and public histories. -/
namespace OwfCommit.CHVLastStep

open ClassicalInteraction Matrix ProverInstruments SourceStopExecution SourceStopExecution.Recorder
open RecorderInstrument PreKeyInstrument CausalIH
open scoped Classical ENNReal ComplexOrder
noncomputable section
set_option quotPrecheck false

open private OwfCommit.SourceStopExecution.Quantum.projector
  OwfCommit.SourceStopExecution.Quantum.projector_adjoint from OwfCommit.Recording.SourceStopExecution

/-- A subsequent full basis read can only refine the observed coarse
record. The state in this statement may be any normalized density. -/
theorem posterior_fiber {d : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (read : Fin d → Z) (ρ : State d) (z : Z)
    (seen : z ∈ (Quantum.law (Quantum.measure read) ρ).support)
    {w : Fin d} (basis : w ∈ (Quantum.basis (Quantum.posterior (Quantum.measure read) ρ z)).support) :
    read w = z := by
  by_contra different
  have eq := congrArg (fun M : Operator d => M w w) (Quantum.posterior_weight (Quantum.measure read) ρ z)
  change ((Quantum.law (Quantum.measure read) ρ z).toReal : ℂ) *
    (Quantum.posterior (Quantum.measure read) ρ z).density w w =
    (∑ _ : Fin 1, OwfCommit.SourceStopExecution.Quantum.projector read z * ρ.density *
      (OwfCommit.SourceStopExecution.Quantum.projector read z)ᴴ) w w at eq
  rw [Fintype.sum_unique, OwfCommit.SourceStopExecution.Quantum.projector_adjoint,
    OwfCommit.SourceStopExecution.Quantum.projector] at eq
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, different] at eq
  have nz := (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp seen) (PMF.apply_ne_top _ _)).ne'
  have diag := eq.resolve_left nz
  exact (PMF.mem_support_iff _ _).mp basis (by rw [Quantum.basis_apply,diag]; simp)

open private OwfCommit.SourceInstrument.measured_applyBefore from OwfCommit.Extraction.SourceInstrument

/-- The physical first read has the same support property after applying
the lookahead and sampling the actual fingerprint seed. -/
theorem firstRead_fiber {d sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
    (R : Operations sites padded d estimates seeds indices fingerprints Image) [Nonempty (Fin seeds)]
    (c : Fin padded) (ρ : State d) {q : (Fin seeds × Record indices fingerprints) × State d}
    (seen : q ∈ (measured (CHVSharedTerminal.firstRead R c) ρ).support)
    {w : Fin d} (basis : w ∈ (Quantum.basis q.2).support) :
    R.read c q.1.1 w = q.1.2 := by
  rw [CHVSharedTerminal.firstRead, OwfCommit.SourceInstrument.measured_applyBefore,
    SourceInstrument.measured_keepThen, SourceInstrument.measured_sample, PMF.bind_map] at seen
  obtain ⟨g,_,gSeen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨z,zSeen,eq'⟩ := (PMF.mem_support_map_iff _ _ _).mp gSeen
  subst q
  obtain ⟨a,aSeen,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (show z ∈ ((Quantum.law (Quantum.measure (R.read c g)) (Quantum.rotate R.lookahead ρ)).map
      (fun a => (a,Quantum.posterior (Quantum.measure (R.read c g)) (Quantum.rotate R.lookahead ρ) a))).support from zSeen)
  subst z
  exact posterior_fiber _ _ _ aSeen basis

def mass {X : Type} (μ : PMF X) (test : X → Bool) : ℝ≥0∞ := (μ.map test) true

theorem mass_bind {A B : Type} (μ : PMF A) (next : A → PMF B) (test : B → Bool) :
    mass (μ.bind next) test = expect μ (fun x => mass (next x) test) := by
  rw [mass, PMF.map_bind, PMF.bind_apply]
  rfl

theorem mass_mono {X : Type} (μ : PMF X) {p q : X → Bool}
    (implies : ∀ x ∈ μ.support, p x = true → q x = true) : mass μ p ≤ mass μ q := by
  simp only [mass, PMF.map_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases seen : x ∈ μ.support
  · by_cases yes : p x = true
    · simp [yes, implies x seen yes]
    · simp [Ne.symm yes]
  · rw [PMF.mem_support_iff, not_not] at seen
    simp [seen]

/-- The same distribution of pre-call states is used in both experiments.
It may include arbitrary public targets, strategies, and aborts. -/
theorem mixture_le {A B C : Type} (μ : PMF A) (original : A → PMF B) (returned : A → PMF C)
    (accepts : A → B → Bool) (succeeds : A → C → Bool)
    (pointwise : ∀ a ∈ μ.support, mass (original a) (accepts a) ≤ mass (returned a) (succeeds a)) :
    mass (μ.bind fun a => (original a).map (accepts a)) id ≤
      mass (μ.bind fun a => (returned a).map (succeeds a)) id := by
  simp only [mass, PMF.map_id, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases seen : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (pointwise a seen) zero_le
  · rw [PMF.mem_support_iff, not_not] at seen
    simp [seen]

theorem bind_le {A B C : Type} (μ : PMF A) (original : A → PMF B) (returned : A → PMF C)
    (accepts : B → Bool) (succeeds : C → Bool)
    (pointwise : ∀ a ∈ μ.support, mass (original a) accepts ≤ mass (returned a) succeeds) :
    mass (μ.bind original) accepts ≤ mass (μ.bind returned) succeeds := by
  simpa only [mass, PMF.map_bind, PMF.map_id] using
    mixture_le μ original returned (fun _ => accepts) (fun _ => succeeds) pointwise

private theorem mass_map {X Y : Type} (p : PMF X) (f : X → Y) (test : Y → Bool) :
    mass (p.map f) test = mass p (fun x => test (f x)) := by
  rw [mass, PMF.map_comp]
  rfl

private theorem mass_pure {X : Type} (x : X) (test : X → Bool) :
    mass (PMF.pure x) test = if test x then 1 else 0 := by
  rw [mass, PMF.pure_map, PMF.pure_apply]
  cases test x <;> simp

section Native

open NativeSourcePair CHVJointOracle CHVSharedTerminal HeavyParentInstrument
open private OwfCommit.CHVJointOracle.labels_continue OwfCommit.CHVJointOracle.labels_report
  OwfCommit.CHVJointOracle.labels_pure OwfCommit.CHVJointOracle.labels_instrument
  OwfCommit.CHVJointOracle.withCycle from OwfCommit.Extraction.CHV.JointOracle
open private OwfCommit.CHVSharedTerminal.continueFirst OwfCommit.CHVSharedTerminal.firstAt
  OwfCommit.CHVSharedTerminal.deadResult OwfCommit.CHVSharedTerminal.selectLast
  from OwfCommit.Extraction.CHV.SharedTerminal

variable {d sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image) [Nonempty (Fin seeds)]
  (site : Fin sites) (hit : Fin indices → Bool)
  (good : Fin indices → Fin seeds → Fin fingerprints → Bool)

private abbrev First := Outcome estimates seeds indices fingerprints
private abbrev Last := Final d estimates seeds
private abbrev Output := Option
  (Sum (First (estimates := estimates) (seeds := seeds) (indices := indices)
    (fingerprints := fingerprints) × Last (d := d) (estimates := estimates) (seeds := seeds))
    (Last (d := d) (estimates := estimates) (seeds := seeds)))

/-- Positivity is an event on the actual witness and its current seed. -/
def witnessTest : Last (d := d) (estimates := estimates) (seeds := seeds) → Bool
  | none => false
  | some (_,g,w) =>
    R.accepted w && hit (R.index site w) &&
      good (R.index site w) g (R.fingerprint g (R.image site w))

/-- Score the unmodified joint output using the coarse first record.
Distinctness and both native validity checks are part of this event. -/
def pairTest : Output (d := d) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints) → Bool
  | some (.inl (some (_,g,some (z,h),_),some (_,g',w))) =>
    R.accepted w && decide (z ≠ R.index site w) &&
      ((hit z && good z g h) ||
        (hit (R.index site w) && good (R.index site w) g' (R.fingerprint g' (R.image site w))))
  | _ => false

private def checkedTest (out : Output (d := d) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints)) : Bool :=
  witnessTest R site hit good (OwfCommit.CHVSharedTerminal.selectLast R site hit out)

omit [Nonempty (Fin seeds)] in
private theorem witness_filter (q : Last (d := d) (estimates := estimates) (seeds := seeds)) :
    witnessTest R site hit good (q.filter (fun a => R.accepted a.2.2 && hit (R.index site a.2.2))) =
      witnessTest R site hit good q := by
  rcases q with _ | ⟨_,g,w⟩
  · rfl
  cases valid : R.accepted w <;> cases found : hit (R.index site w) <;>
    simp [Option.filter,witnessTest,valid,found]

omit [Nonempty (Fin seeds)] in
private theorem labels_firstMatch (e : Fin estimates) (g : Fin seeds) (ρ : State d) :
    labels (readFirstMatch (d := d) e g) ρ = (Quantum.basis ρ).map (fun w : Fin d => some (e,g,w)) := by
  simp only [readFirstMatch, OwfCommit.CHVJointOracle.labels_report,
    OwfCommit.CHVJointOracle.labels_instrument, Quantum.basis]

omit [Nonempty (Fin seeds)] in
private theorem record_measurement {c : Fin padded} (clock : c.val = site.val) (g : Fin seeds)
    {w : Fin d} {z : Fin indices} {h : Fin fingerprints}
    (read : R.read c g w = some (z,h)) :
    R.accepted w = true ∧ R.index site w = z ∧ R.fingerprint g (R.image site w) = h := by
  have site_eq : (⟨c.val,by rw [clock]; exact site.isLt⟩ : Fin sites) = site := Fin.ext clock
  unfold Operations.read at read
  rw [dite_eq_left (by rw [clock]; exact site.isLt),site_eq] at read
  by_cases valid : R.accepted w = true
  · simpa [valid] using read
  · simp [valid] at read

private theorem finish_le
    (unique : ∀ z z', hit z = true → hit z' = true → z = z')
    (e : Fin estimates) (c : Fin padded) (clock : c.val = site.val)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d)
    {a : (Fin seeds × Record indices fingerprints) × State d}
    (seen : a ∈ (measured (firstRead R c) ρ).support) :
    mass (labels (finishFirst R none e c tape j a.1) a.2) (pairTest R site hit good) ≤
      mass (labels (finishFirst R (some hit) e c tape j a.1) a.2) (checkedTest R site hit good) := by
  rcases a with ⟨⟨g,record⟩,σ⟩
  cases record with
  | none =>
    simp only [finishFirst, OwfCommit.CHVSharedTerminal.continueFirst,
      OwfCommit.CHVJointOracle.labels_report,mass_map]
    have empty : ∀ r : Bool × Last (d := d) (estimates := estimates) (seeds := seeds),
        pairTest R site hit good (some (.inl (some (e,g,none,r.1),r.2))) = false := by
      intro r
      rfl
    simp only [empty,mass]
    simp
  | some r =>
    obtain ⟨z,h⟩ := r
    cases found : hit z with
    | false =>
      simp only [finishFirst,found,Bool.false_eq_true,ite_false,
        OwfCommit.CHVSharedTerminal.continueFirst,OwfCommit.CHVJointOracle.labels_report,mass_map]
      apply mass_mono
      intro q _ eligible
      rcases q with ⟨ok, _ | ⟨e',g',w⟩⟩
      · cases eligible
      · change (R.accepted w && decide (z ≠ R.index site w) &&
          ((hit z && good z g h) ||
            (hit (R.index site w) && good (R.index site w) g' (R.fingerprint g' (R.image site w))))) =
            true at eligible
        simp only [found,Bool.false_and,Bool.false_or,Bool.and_eq_true_iff] at eligible
        simp only [checkedTest, OwfCommit.CHVSharedTerminal.selectLast, Sum.elim_inl]
        rw [witness_filter]
        exact Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨eligible.1.1,eligible.2.1⟩,eligible.2.2⟩
    | true =>
      simp only [finishFirst,found,ite_true,OwfCommit.CHVSharedTerminal.continueFirst,
        OwfCommit.CHVJointOracle.labels_report,labels_firstMatch,mass_map,Function.comp_apply]
      by_cases positive : good z g h = true
      · have full : mass (Quantum.basis σ)
            (fun w => checkedTest R site hit good (some (.inr (some (e,g,w))))) = 1 := by
          apply le_antisymm (PMF.coe_le_one _ _)
          have all := mass_mono (Quantum.basis σ) (p := fun _ => true)
            (q := fun w => checkedTest R site hit good (some (.inr (some (e,g,w))))) (by
              intro w fine _
              obtain ⟨valid,index,fingerprint⟩ := record_measurement R site clock g
                (firstRead_fiber R c ρ seen fine)
              simp only [checkedTest, OwfCommit.CHVSharedTerminal.selectLast, Sum.elim_inr, id_eq]
              rw [witness_filter]
              simp [witnessTest,valid,index,fingerprint,found,positive])
          have total : mass (Quantum.basis σ) (fun _ => true) = 1 := by
            simpa [mass, PMF.map_apply] using (Quantum.basis σ).tsum_coe
          exact total ▸ all
        rw [full]
        exact PMF.coe_le_one _ _
      · refine (mass_mono _ (q := fun _ => false) ?_).trans ?_
        · intro q _ eligible
          rcases q with ⟨ok, _ | ⟨e',g',w⟩⟩
          · cases eligible
          · change (R.accepted w && decide (z ≠ R.index site w) &&
              ((hit z && good z g h) ||
                (hit (R.index site w) && good (R.index site w) g' (R.fingerprint g' (R.image site w))))) =
                true at eligible
            simp only [found,Bool.true_and,Bool.and_eq_true_iff,Bool.or_eq_true] at eligible
            rcases eligible.2 with first | last
            · exact (positive first).elim
            · exact ((of_decide_eq_true eligible.1.2) (unique _ _ found last.1)).elim
        · simp [mass]

/-- Compare the two readings at the actual first live native cycle.
The continuation in each experiment receives precisely the same
coarse post-measurement state. -/
theorem firstThen_le
    (unique : ∀ z z', hit z = true → hit z' = true → z = z')
    (e : Fin estimates) (c : Fin padded) (clock : c.val = site.val)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    mass (labels (firstThen R none e c tape j) ρ) (pairTest R site hit good) ≤
      mass (labels (firstThen R (some hit) e c tape j) ρ) (checkedTest R site hit good) := by
  simp only [firstThen_seq, OwfCommit.CHVJointOracle.labels_continue, Program.run_ofInstrument]
  exact bind_le (measured (firstRead R c) ρ)
      (fun a => labels (finishFirst R none e c tape j a.1) a.2)
      (fun a => labels (finishFirst R (some hit) e c tape j a.1) a.2)
      (pairTest R site hit good) (checkedTest R site hit good)
      (fun _ => finish_le R site hit good unique e c clock tape j ρ)

private theorem firstAt_le
    (unique : ∀ z z', hit z = true → hit z' = true → z = z')
    (alive : Bool) (c : Fin padded) (clock : c.val = site.val)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    mass (labels (OwfCommit.CHVSharedTerminal.firstAt R none alive c tape j) ρ)
      (pairTest R site hit good) ≤
    mass (labels (OwfCommit.CHVSharedTerminal.firstAt R (some hit) alive c tape j) ρ)
      (checkedTest R site hit good) := by
  cases alive with
  | false =>
    simp only [OwfCommit.CHVSharedTerminal.firstAt, Bool.false_eq_true, ite_false,
      OwfCommit.CHVJointOracle.labels_pure, mass_pure]
    rfl
  | true =>
    simp only [OwfCommit.CHVSharedTerminal.firstAt, ite_true,
      OwfCommit.CHVJointOracle.labels_continue, Program.run_ofInstrument]
    apply bind_le
    intro a _
    rcases a with ⟨_ | e,σ⟩
    · simp only [OwfCommit.CHVJointOracle.labels_pure, mass_pure]
      rfl
    · exact firstThen_le R site hit good unique e c clock tape j σ

open private OwfCommit.SourceInstrument.continues from OwfCommit.Extraction.SourceInstrument

private theorem terminal_le
    (unique : ∀ z z', hit z = true → hit z' = true → z = z') :
    ∀ {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) (alive : Bool) (ρ : State d),
      (tape i).val = site.val →
      mass (labels (terminalProgram R none alive T tape i j) ρ) (pairTest R site hit good) ≤
        mass (labels (terminalProgram R (some hit) alive T tape i j) ρ) (checkedTest R site hit good) := by
  intro T
  induction T with
  | zero => exact fun _ i => i.elim0
  | succ T ih =>
    intro tape i j alive ρ clock
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [terminalProgram,Fin.cases_zero,OwfCommit.CHVJointOracle.labels_pure,mass_pure]
      exact le_rfl
    · revert clock
      refine Fin.cases ?_ (fun l => ?_) i
      · intro clock
        simp only [terminalProgram,Fin.cases_succ,Fin.cases_zero]
        exact firstAt_le R site hit good unique alive (tape 0) clock (Fin.tail tape) k ρ
      · intro clock
        simp only [terminalProgram,Fin.cases_succ,OwfCommit.CHVJointOracle.withCycle,
          OwfCommit.CHVJointOracle.labels_continue,Program.run_ofInstrument]
        apply bind_le
        intro a _
        exact ih (Fin.tail tape) l k (OwfCommit.SourceInstrument.continues _) a.2 clock

/-- Success of the actual checked native terminal program dominates
the original paired-event success on every state before that program.
The recorded first cycle, intermediate repairs and second read belong
to the one native implementation. -/
theorem terminalProgram_le
    (unique : ∀ z z', hit z = true → hit z' = true → z = z')
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) (alive : Bool) (ρ : State d)
    (clock : (tape i).val = site.val) :
    mass (labels (terminalProgram R none alive T tape i j) ρ) (pairTest R site hit good) ≤
      mass (labels (checkedProgram R site hit alive tape i j) ρ) (witnessTest R site hit good) := by
  rw [checkedProgram,OwfCommit.CHVJointOracle.labels_report,mass_map]
  exact terminal_le R site hit good unique tape i j alive ρ clock

end Native

section Ready

open NativeIHSource NativeSourcePair CHVJointOracle InteractiveHashing CHVSharedTerminal
open private OwfCommit.CHVSharedTerminal.honestProjection from OwfCommit.Extraction.CHV.SharedTerminal
open private OwfCommit.CHVJointOracle.readyOperations
  OwfCommit.CHVJointOracle.labels_report from OwfCommit.Extraction.CHV.JointOracle
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout

variable {Θ S : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}

local notation "PublicReport" => NativePairReadout.Readouts (Θ := Θ) (m := m) (k := k)
  (indices := indices) (seeds := seeds) (fingerprints := fingerprints) (d := d)

/-- The original CHV event on the public typed report and its observed
seed and fingerprint. Neither validity nor positivity is needed to
define the shared oracle itself. -/
def readyPairTest (index : Fin indices ≃ Bits k) (target : Bits (k+m))
    (good : Θ → Bits (k+m) → Observation seeds fingerprints → Bool) : Option PublicReport → Bool
  | some ⟨θ,τ,some a,some (b,observed)⟩ =>
    a.valid && b.valid && decide (a.index ≠ b.index) &&
      ((decide (lookupIndex index τ a.index = target) && good θ target a.observed) ||
        (decide (lookupIndex index τ b.index = target) && good θ target observed))
  | _ => false

variable (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)
  (control : P.Control) (τ : PublicTranscript m k)
  (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
    (indices := indices) P.format control.1)
  (target : Bits (k+m)) (good : Θ → Bits (k+m) → Observation seeds fingerprints → Bool)

local notation "R" => (OwfCommit.CHVJointOracle.readyOperations P control τ B)
local notation "hit₀" => (fun z => decide (lookupIndex P.index τ z = target))
local notation "good₀" => (fun (_ : Fin indices) g h => good control.1 target (g,h))

/-- The score of the full returned native witness and its own seed. -/
def readyWitnessTest : Final d estimates seeds → Bool :=
  witnessTest R control.2.site hit₀ good₀

/-- Compare the original public joint report and the checked returned
witness from the very same ready state. The uniform label map guarantees
that two distinct opening indices cannot both match the target. -/
theorem ready_le [Nonempty (Fin seeds)] (ρ : State d) :
    mass (labels (readyHonest P control τ B) ρ) (readyPairTest P.index target good) ≤
      mass (labels (readyChecked P control τ B target) ρ) (readyWitnessTest P control τ B target good) := by
  have unique : ∀ z z', hit₀ z = true → hit₀ z' = true → z = z' := by
    intro z z' hz hz'
    exact lookupIndex_injective P.index τ ((of_decide_eq_true hz).trans (of_decide_eq_true hz').symm)
  have clock : (control.2.schedule control.2.slots.1).val = control.2.site.val := by
    rw [control.2.schedule_first]
    rfl
  have compare := terminalProgram_le R control.2.site hit₀ good₀ unique control.2.schedule control.2.slots.1
    control.2.slots.2 B.start.alive ρ clock
  rw [readyHonest, OwfCommit.CHVJointOracle.labels_report, mass_map]
  convert compare using 2
  funext q
  rcases q with _ | ⟨⟨_ | ⟨e,g,_ | ⟨z,h⟩,ok⟩,_ | ⟨e',g',w⟩⟩ | last⟩
  all_goals rfl

private theorem reference_mass {X : Type} (Q : HeavyParentInstrument.Program X d)
    {r : ℕ} (joint : JointOperator d r) (ρ : State d)
    (reduced : SourceRootReadout.reduced joint = ρ.density) (test : X → Bool) :
    RecorderMarginals.eventMass Q.instrument joint (fun a => test (Q.report a) = true) =
      (mass (labels Q ρ) test).toReal := by
  rw [SourceRootReadout.eventMass_reduced,reduced,labels,HeavyParentInstrument.Program.run_labels,mass_map,mass,
    PMF.map_apply,tsum_fintype, ENNReal.toReal_sum]
  · unfold RecorderMarginals.eventMass
    apply Finset.sum_congr rfl
    intro a _
    by_cases positive : test (Q.report a) = true
    · simp only [positive,ite_true, Quantum.law_apply,
        SourceRootReadout.unitReference_branch, OwfCommit.SourceRootReadout.trace_unitReference]
      have psd : (SourceRootReadout.branchOperator Q.instrument a ρ.density).PosSemidef :=
        Matrix.posSemidef_sum _ (fun k _ => ρ.positive.mul_mul_conjTranspose_same _)
      exact (ENNReal.toReal_ofReal (Complex.nonneg_iff.mp psd.trace_nonneg).1).symm
    · simp [positive]
  · intro a _
    split
    · exact PMF.apply_ne_top _ _
    · simp

/-- The comparison also holds as a branch-trace inequality with an
inaccessible, possibly entangled reference carried through both calls. -/
theorem ready_ref_le [Nonempty (Fin seeds)] {r : ℕ}
    (joint : JointOperator d r) (ρ : State d) (reduced : SourceRootReadout.reduced joint = ρ.density) :
    let original := readyHonest P control τ B
    let returned := readyChecked P control τ B target
    RecorderMarginals.eventMass original.instrument joint
        (fun a => readyPairTest P.index target good (original.report a) = true) ≤
      RecorderMarginals.eventMass returned.instrument joint
        (fun a => readyWitnessTest P control τ B target good (returned.report a) = true) := by
  dsimp only
  rw [reference_mass _ joint ρ reduced,reference_mass _ joint ρ reduced]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (ready_le P control τ B target good ρ)

end Ready

end
end OwfCommit.CHVLastStep
