import OwfCommit.Recording.SourceRootReadout

/-! The measured source recorder hands its earlier classical records and its
state after the stopping estimate to the next protocol phase. -/
namespace OwfCommit.SourceCapture

open ClassicalInteraction Matrix ProverInstruments SourceStopExecution SourceStopExecution.Recorder
open scoped ENNReal

noncomputable section

abbrev Records (padded estimates seeds indices fingerprints : ℕ) :=
  Kernel.Log (padded := padded) (Outcome := Outcome estimates seeds indices fingerprints)

structure Capture (T padded d estimates seeds indices fingerprints : ℕ) where
  stop : Fin T
  records : Records padded estimates seeds indices fingerprints
  terminal : Option (Fin estimates × State d)

variable {sites padded d estimates seeds indices fingerprints T : ℕ} {Image : Type}
variable (R : Operations sites padded d estimates seeds indices fingerprints Image)

local notation "Log" => Records padded estimates seeds indices fingerprints
local notation "Result" => Capture T padded d estimates seeds indices fingerprints

/-- Decode the first positive record for a source. This is a classical
function of the saved log and the protected source transcripts. -/
def firstCandidate [Nonempty (Fin seeds)] (log : Log) (c : Fin sites) : Option ℕ :=
  R.kernel.savedLog log c

variable [Nonempty (Fin seeds)]

/-- Execute the continuing cycles in order, retaining every raw outcome
and the memory handed to the stopping estimate. -/
private def runPrefix (s : Memory d) : (T : ℕ) → (Fin T → Fin padded) → Fin T → PMF (Memory d × Log)
  | 0, _, j => j.elim0
  | n + 1, tape, j => Fin.cases (PMF.pure (s, [])) (fun k =>
      (R.draw s (tape 0)).bind fun o =>
        (runPrefix (R.advance s (tape 0) o) n (Fin.tail tape) k).map fun p =>
          (p.1, (tape 0, o) :: p.2)) j

private theorem prefix_checkpoint (s : Memory d) (old : Log)
    (tape : Fin T → Fin padded) (j : Fin T) :
    (runPrefix R s T tape j).map (fun p => (p.1, old ++ p.2)) =
      R.kernel.logged.checkpoint (s, old) T tape j := by
  induction T generalizing s old with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [runPrefix, Kernel.checkpoint, PMF.pure_map]
    · simp only [runPrefix, Kernel.checkpoint, Fin.cases_succ, PMF.map_bind, PMF.map_comp,
        Function.comp_def, Kernel.logged, Operations.kernel]
      congr 1
      funext o
      simpa only [List.append_assoc, List.singleton_append, Kernel.logged, Operations.kernel] using
        ih (R.advance s (tape 0) o) (old ++ [(tape 0, o)]) (Fin.tail tape) k

private theorem prefix_eq_checkpoint (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) :
    runPrefix R s T tape j = R.kernel.logged.checkpoint (s, []) T tape j := by
  have h := prefix_checkpoint R s [] tape j
  change (runPrefix R s T tape j).map id = _ at h
  rwa [PMF.map_id] at h

/-- Measure at a fixed private stop on a fixed source-choice tape. The
last operation is the estimate, so its posterior is ready for the real suffix. -/
def atStop (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) : PMF Result :=
  (runPrefix R s T tape j).bind fun p =>
    (R.stopEstimate p.1).map fun terminal => ⟨j, p.2, terminal⟩

/-- Sample the private stop and source choices and measure the source prefix. -/
def measure [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) : PMF Result :=
  (PMF.uniformOfFintype (Fin T)).bind fun j =>
    (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape => atStop R s tape j

/-- The heavy sets label proof events. They do not affect a physical source
operation, its raw log, or the stopped conditional state. -/
theorem measure_with_heavy [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (heavy : Fin sites → Fin indices → Finset Image) (s : Memory d) :
    measure (T := T) {R with heavy := heavy} s = measure R s := by
  have samePrefix (k : ℕ) (m : Memory d) (tape : Fin k → Fin padded) (j : Fin k) :
      runPrefix {R with heavy := heavy} m k tape j = runPrefix R m k tape j := by
    induction k generalizing m with
    | zero => exact j.elim0
    | succ k ih =>
      refine Fin.cases rfl (fun a => ?_) j
      simp only [runPrefix, Fin.cases_succ]
      change (R.draw m (tape 0)).bind _ = (R.draw m (tape 0)).bind _
      congr 1
      funext o
      rw [ih]
      rfl
  simp only [measure,atStop,samePrefix]
  rfl

private theorem checkpoint_eq_virtual {S O : Type} (K : Kernel S O padded) (s : S)
    (tape : Fin T → Fin padded) (j : Fin T) :
    K.checkpoint s T tape j = (K.run s T tape).map (fun out => K.before s tape out j) := by
  have constant (m : S) : ((K.draw m (tape j)).map (m, ·)).map Prod.fst = PMF.pure m := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  have h := congrArg (fun μ : PMF (S × O) => μ.map Prod.fst) (K.checkpoint_marginal s tape j)
  simpa only [PMF.map_bind, constant, PMF.bind_pure, PMF.map_comp, Function.comp_def] using h.symm

/-- The joint law is the virtual prefix followed by a fresh stopping
estimate. Only records strictly before `j` are returned. -/
theorem atStop_eq_virtual (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) :
    atStop R s tape j = (R.kernel.logged.run (s, []) T tape).bind fun out =>
      let m := (R.kernel.logged.before (s, []) tape out j).1
      (R.stopEstimate m).map fun terminal =>
        ⟨j, (List.ofFn fun k => (tape k, out k)).take j.val, terminal⟩ := by
  simp only [atStop, prefix_eq_checkpoint, checkpoint_eq_virtual, PMF.bind_map,
    Function.comp_def, Kernel.logged_before, List.nil_append]

/-- A supported output has an actual virtual prefix with that same raw
log and with a stopping estimate supporting the returned posterior. -/
theorem atStop_supported (s : Memory d) (tape : Fin T → Fin padded) (j : Fin T) (p : Result)
    (h : p ∈ (atStop R s tape j).support) :
    ∃ out ∈ (R.kernel.logged.run (s, []) T tape).support,
      p.stop = j ∧ p.records = (List.ofFn fun k => (tape k, out k)).take j.val ∧
      p.terminal ∈ (R.stopEstimate (R.kernel.logged.before (s, []) tape out j).1).support := by
  rw [atStop_eq_virtual] at h
  obtain ⟨out, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨terminal, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨out, ho, rfl, rfl, ht⟩

/-- The same joint law holds when the stop and source choices are sampled. -/
theorem measure_eq_virtual [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    measure (T := T) R s = (PMF.uniformOfFintype (Fin T)).bind fun j =>
      (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
        (R.kernel.logged.run (s, []) T tape).bind fun out =>
          let m := (R.kernel.logged.before (s, []) tape out j).1
          (R.stopEstimate m).map fun terminal =>
            ⟨j, (List.ofFn fun k => (tape k, out k)).take j.val, terminal⟩ := by
  simp only [measure, atStop_eq_virtual]

/-- Each source contributes its earliest positive private index, even if
later cycles fail, repeat it, or report a different index. -/
theorem firstCandidate_eq_saved (s : Memory d) (tape : Fin T → Fin padded)
    (out : Fin T → Outcome estimates seeds indices fingerprints) (j : Fin T) (c : Fin sites) :
    firstCandidate R ((List.ofFn fun k => (tape k, out k)).take j.val) c =
      SourceStopExecution.saved (SourceStopExecution.trace (sites := sites) R.positive tape out) j c := by
  simpa only [Kernel.logged_before, List.nil_append, firstCandidate, Operations.kernel] using
    R.kernel.savedLog_before s tape out j c

/-- Attach the candidate table to the same record and posterior passed to
the next phase. Candidate lookup has no effect on the quantum state. -/
def handoff [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    PMF (Result × (Fin sites → Option ℕ)) :=
  (measure R s).map fun p => (p, firstCandidate R p.records)

/-- The handoff has the same joint distribution as reading the first
positive candidate per source and the final estimate on the virtual path. -/
theorem handoff_eq_virtual [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    handoff (T := T) R s = (PMF.uniformOfFintype (Fin T)).bind fun j =>
      (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
        (R.kernel.logged.run (s, []) T tape).bind fun out =>
          let m := (R.kernel.logged.before (s, []) tape out j).1
          let log := (List.ofFn fun k => (tape k, out k)).take j.val
          (R.stopEstimate m).map fun terminal =>
            (⟨j, log, terminal⟩,
              SourceStopExecution.saved
                (SourceStopExecution.trace (sites := sites) R.positive tape out) j) := by
  have candidates (j : Fin T) (tape : Fin T → Fin padded)
      (out : Fin T → Outcome estimates seeds indices fingerprints) :
      firstCandidate R ((List.ofFn fun k => (tape k, out k)).take j.val) =
        SourceStopExecution.saved (SourceStopExecution.trace (sites := sites) R.positive tape out) j :=
    funext (firstCandidate_eq_saved R s tape out j)
  simp only [handoff, measure_eq_virtual, PMF.map_bind, PMF.map_comp, Function.comp_def, candidates]

omit [Nonempty (Fin seeds)] in
/-- On a successful terminal estimate the state is the corresponding
conditional estimate state. A halted memory cannot yield such an output. -/
theorem terminal_posterior (m : Memory d) (e : Fin estimates) (σ : State d)
    (h : some (e, σ) ∈ (R.stopEstimate m).support) :
    m.alive = true ∧ some e ∈ (Quantum.law R.estimate m.state).support ∧
      σ = Quantum.posterior R.estimate m.state (some e) := by
  cases alive : m.alive
  · simp [Operations.stopEstimate, alive, PMF.support_pure] at h
  · simp only [Operations.stopEstimate, alive, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨o, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    cases o with
    | none => cases he
    | some e' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨rfl, ho, rfl⟩

omit [Nonempty (Fin seeds)] in
/-- The posterior has the exact unnormalized branch operator of the
stopping estimate when multiplied by the estimate's probability. -/
theorem terminal_weighted_density (m : Memory d) (e : Fin estimates) (σ : State d)
    (h : some (e, σ) ∈ (R.stopEstimate m).support) :
    (Quantum.law R.estimate m.state (some e)).toReal • σ.density =
      SourceRootReadout.branchOperator R.estimate (some e) m.state.density := by
  rw [(terminal_posterior R m e σ h).2.2]
  exact Quantum.posterior_weight _ _ _

/-- Appending the fresh trial to the returned state reproduces the old
measurement of the source log and terminal basis outcome. -/
theorem measure_fresh_eq_stoppedWithLog [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    (measure (T := T) R s).bind (fun p =>
      (match p.terminal with
        | none => PMF.pure none
        | some (_, ρ) => (Quantum.basis (Quantum.rotate R.lookahead ρ)).map some).map
        (fun out => (p.stop, p.records, out))) = R.stoppedWithLog (T := T) s := by
  simp only [measure, atStop, prefix_eq_checkpoint, Operations.stoppedWithLog,
    Kernel.withFreshStop, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, Operations.fresh_eq]
  rfl

private theorem finite_map {X Y : Type} {μ : PMF X} (h : μ.support.Finite) (f : X → Y) :
    (μ.map f).support.Finite := by
  rw [PMF.support_map]
  exact h.image f

private theorem finite_bind {X Y : Type} {μ : PMF X} {f : X → PMF Y} (h : μ.support.Finite)
    (hf : ∀ x ∈ μ.support, (f x).support.Finite) : (μ.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact h.biUnion hf

omit [Nonempty (Fin seeds)] in
private theorem stopEstimate_finite (m : Memory d) : (R.stopEstimate m).support.Finite := by
  cases h : m.alive
  · simp [Operations.stopEstimate, h, PMF.support_pure]
  · simp only [Operations.stopEstimate, h, Bool.not_true, Bool.false_eq_true, ite_false]
    exact finite_map (Set.toFinite _) _

/-- The measurement has finite support even though returned density
matrices live in a continuous state space. -/
theorem measure_finite [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    (measure (T := T) R s).support.Finite := by
  rw [measure_eq_virtual]
  refine finite_bind (Set.toFinite _) (fun j _ => ?_)
  refine finite_bind (Set.toFinite _) (fun tape _ => ?_)
  exact finite_bind (Set.toFinite _) fun _ _ => finite_map (stopEstimate_finite R _) _

theorem handoff_finite [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    (handoff (T := T) R s).support.Finite :=
  finite_map (measure_finite R s) _

end
end OwfCommit.SourceCapture
