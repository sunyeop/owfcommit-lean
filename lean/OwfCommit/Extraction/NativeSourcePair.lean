import OwfCommit.Recording.SourceStopExecution
import OwfCommit.Opening.TerminalWitness

/-!
# A two-opening test from a sampled source pair

Keep a coarse record of the first opening and read the full witness only at the terminal
step. With injective labels, the test for two valid openings with distinct labels has exactly
the success probability of the recorder's pair sampler.
-/
namespace OwfCommit.NativeSourcePair

open SourceStopExecution SourceRecordCounting ClassicalInteraction
open SourceStopExecution.Recorder
open scoped Classical Kronecker
noncomputable section

/-- Keep the original checkpoints as well as the outcomes at the two slots. -/
structure PairRun (State First Last : Type) where
  beforeFirst : State
  first : First
  beforeLast : State
  last : Last

def PairRun.mapLast {State First Last B : Type} (f : Last → B)
    (z : PairRun State First Last) : PairRun State First B :=
  ⟨z.beforeFirst,z.first,z.beforeLast,f z.last⟩

section Kernel

variable {State First Last B : Type} {padded T : ℕ}
  (K : Kernel State First padded)

/-- Replay only through the second selected slot. The first selected
outcome is the actual coarse outcome, followed by its actual advance.
The terminal sampler replaces the last draw and has no later repair. -/
def pairTo (last : State → Fin padded → PMF Last) (start : State) :
    (T : ℕ) → (Fin T → Fin padded) → Fin T → Fin T → PMF (Option (PairRun State First Last))
  | 0, _, i, _ => i.elim0
  | n+1, tape, i, j => Fin.cases (PMF.pure none) (fun k =>
      (K.draw start (tape 0)).bind fun first =>
        let next := K.advance start (tape 0) first
        Fin.cases
          ((K.checkpoint next n (Fin.tail tape) k).bind fun beforeLast =>
            (last beforeLast (tape k.succ)).map fun final =>
              some ⟨start,first,beforeLast,final⟩)
          (fun l => pairTo last next n (Fin.tail tape) l k) i) j

theorem pairTo_draw (start : State) (tape : Fin T → Fin padded) (i j : Fin T) (ordered : i < j) :
    pairTo K K.draw start T tape i j = (K.run start T tape).map (fun out =>
      some ⟨K.before start tape out i,out i,K.before start tape out j,out j⟩) := by
  induction T generalizing start with
  | zero => exact i.elim0
  | succ T ih =>
    revert ordered
    refine Fin.cases ?_ (fun j => ?_) j
    · intro ordered
      exact (Nat.not_lt_zero _ ordered).elim
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simp only [pairTo, Fin.cases_succ, Fin.cases_zero, Kernel.run, Kernel.before,
        PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
      congr 1
      funext first
      have joint := K.checkpoint_marginal (K.advance start (tape 0) first) (Fin.tail tape) j
      have h := congrArg (fun μ => PMF.map (fun p : State × First =>
        some (⟨start,first,p.1,p.2⟩ : PairRun State First First)) μ) joint
      simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.tail] using h.symm
    · intro ordered
      simp only [pairTo, Fin.cases_succ, Kernel.run, Kernel.before, PMF.map_bind,
        PMF.map_comp, Function.comp_def, Fin.cons_succ, Fin.tail_cons]
      congr 1
      funext before
      exact ih (K.advance start (tape 0) before) (Fin.tail tape) i j (Nat.lt_of_succ_lt_succ ordered)

/-- Change only the final readout. Earlier states and the state passed
through the first measured branch are preserved. -/
theorem pairTo_mapLast (last : State → Fin padded → PMF Last)
    (next : State → Fin padded → PMF B) (f : Last → B)
    (start : State) (tape : Fin T → Fin padded) (i j : Fin T)
    (agree : ∀ s, (last s (tape j)).map f = next s (tape j)) :
    (pairTo K last start T tape i j).map (Option.map (PairRun.mapLast f)) =
      pairTo K next start T tape i j := by
  induction T generalizing start with
  | zero => exact j.elim0
  | succ T ih =>
    revert agree
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      simp [pairTo, PMF.pure_map]
    refine Fin.cases ?_ (fun i => ?_) i
    · intro agree
      simp only [pairTo, Fin.cases_succ, Fin.cases_zero, PMF.map_bind, PMF.map_comp,
        Function.comp_def, Option.map_some, PairRun.mapLast]
      congr 1
      funext first
      congr 1
      funext before
      rw [← agree, PMF.map_comp]
      rfl
    · intro agree
      simp only [pairTo, Fin.cases_succ, PMF.map_bind]
      congr 1
      funext first
      exact ih (K.advance start (tape 0) first) (Fin.tail tape) i j agree

/-- Only entries strictly before the first slot can affect its checkpoint. -/
theorem checkpoint_congr_before (start : State) (tape other : Fin T → Fin padded) (i : Fin T)
    (agree : ∀ l < i, tape l = other l) :
    K.checkpoint start T tape i = K.checkpoint start T other i := by
  induction T generalizing start with
  | zero => exact i.elim0
  | succ T ih =>
    revert agree
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    intro agree
    have head : tape 0 = other 0 := agree 0 (Nat.zero_lt_succ _)
    simp only [Kernel.checkpoint, Fin.cases_succ, head]
    congr 1
    funext first
    exact ih _ _ _ i (fun l hl => agree l.succ (Nat.succ_lt_succ hl))

theorem checkpoint_force (start : State) (tape : Fin T → Fin padded) (i j : Fin T)
    (c : Fin padded) (order : i < j) :
    K.checkpoint start T (force tape i j c) i = K.checkpoint start T tape i := by
  apply checkpoint_congr_before
  intro k prior
  rw [force, Function.update_of_ne (ne_of_lt (prior.trans order)), Function.update_of_ne (ne_of_lt prior)]

/-- The retained first state is the original checkpoint, for any terminal
measurement chosen later. No later operation conditions its law. -/
theorem pairTo_first_checkpoint (last : State → Fin padded → PMF Last) (start : State)
    (tape : Fin T → Fin padded) (i j : Fin T) (ordered : i < j) :
    (pairTo K last start T tape i j).map (Option.map PairRun.beforeFirst) =
      (K.checkpoint start T tape i).map some := by
  induction T generalizing start with
  | zero => exact i.elim0
  | succ T ih =>
    revert ordered
    refine Fin.cases ?_ (fun j => ?_) j
    · intro ordered
      exact (Nat.not_lt_zero _ ordered).elim
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simp only [pairTo, Kernel.checkpoint, Fin.cases_succ, Fin.cases_zero, PMF.map_bind,
        PMF.map_comp, Function.comp_def, Option.map_some, PMF.pure_map]
      change ((K.draw start (tape 0)).bind fun first =>
        (K.checkpoint (K.advance start (tape 0) first) T (Fin.tail tape) j).bind fun beforeLast =>
          (last beforeLast (tape j.succ)).map (Function.const Last (some start))) =
            PMF.pure (some start)
      simp only [PMF.map_const, PMF.bind_const]
    · intro ordered
      simp only [pairTo, Kernel.checkpoint, Fin.cases_succ, PMF.map_bind]
      congr 1
      funext before
      exact ih (K.advance start (tape 0) before) (Fin.tail tape) i j (Nat.lt_of_succ_lt_succ ordered)

end Kernel

section Recorder

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)
  [Nonempty (Fin seeds)]

abbrev Final (d estimates seeds : ℕ) := Option (Fin estimates × Fin seeds × Fin d)
abbrev Observed (seeds indices fingerprints : ℕ) := Option (Fin seeds × Record indices fingerprints)

/-- The seed is drawn on an already prepared state. A later score may
depend on the seed, but the full basis read itself does not. -/
def witnessRead (e : Fin estimates) (prepared : ProverInstruments.State d) :
    PMF (Final d estimates seeds) :=
  (PMF.uniformOfFintype (Fin seeds)).bind fun g =>
    (Quantum.basis prepared).map fun j => some (e,g,j)

theorem witnessRead_apply (e : Fin estimates) (prepared : ProverInstruments.State d)
    (g : Fin seeds) (j : Fin d) :
    witnessRead (seeds := seeds) e prepared (some (e,g,j)) =
      (PMF.uniformOfFintype (Fin seeds) g) * Quantum.basis prepared j := by
  rw [witnessRead, PMF.bind_apply, tsum_eq_single g]
  · rw [PMF.map_apply, tsum_eq_single j]
    · simp
    · intro k hk
      simp [Ne.symm hk]
  · intro seed hseed
    have zero : ((Quantum.basis prepared).map (fun k => some (e,seed,k))) (some (e,g,j)) = 0 := by
      rw [PMF.map_apply]
      simp [Ne.symm hseed]
    simp [zero]

/-- Prepare the original state with the saved estimate, draw an independent
seed, and read a full basis witness at the terminal slot. -/
def terminal (s : Memory d) : PMF (Final d estimates seeds) :=
  (R.stopEstimate s).bind fun
    | none => PMF.pure none
    | some (e,ρ) => witnessRead e (Quantum.rotate R.lookahead ρ)

def terminalRead (c : Fin padded) : Final d estimates seeds → Observed seeds indices fingerprints
  | none => none
  | some (_,g,j) => some (g,R.read c g j)

theorem terminal_observed (s : Memory d) (c : Fin padded) :
    (terminal R s).map (terminalRead R c) =
      (R.draw s c).map (Operations.observed (estimates := estimates)) := by
  rw [R.observed_law, R.fresh_eq]
  simp only [terminal, PMF.map_bind, PMF.bind_bind]
  congr 1
  funext o
  rcases o with _ | ⟨e,ρ⟩
  · simp [terminalRead, PMF.pure_map]
  · simp only [witnessRead, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map, terminalRead]
    exact PMF.bind_comm _ _ _

/-- The first opening stops at the coarse measurement. Only public
validity, the private index, and the fingerprint have been read. -/
def firstCoarse (s : Memory d) (c : Fin padded) :
    PMF (Option (Fin estimates × Fin seeds × Record indices fingerprints)) :=
  (R.stopEstimate s).bind fun
    | none => PMF.pure none
    | some (e,ρ) =>
      let prepared := Quantum.rotate R.lookahead ρ
      (PMF.uniformOfFintype (Fin seeds)).bind fun g =>
        (Quantum.law (Quantum.measure (R.read c g)) prepared).map fun z => some (e,g,z)

/-- The continuation uses the posterior of the coarse projector and
undoes the trial before applying the actual repair. -/
def repairFirst (s : Memory d) (c : Fin padded) :
    Option (Fin estimates × Fin seeds × Record indices fingerprints) →
      PMF (Outcome estimates seeds indices fingerprints)
  | none => PMF.pure none
  | some (e,g,z) =>
    (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z)).map
      (fun ok => some (e,g,z,ok))

theorem draw_eq_firstCoarse (s : Memory d) (c : Fin padded) :
    R.draw s c = (firstCoarse R s c).bind (repairFirst R s c) := by
  cases h : s.alive
  · simp [Operations.draw, firstCoarse, Operations.stopEstimate, h, repairFirst]
  · simp only [Operations.draw, firstCoarse, Operations.stopEstimate, h, Bool.not_true,
      Bool.false_eq_true, ite_false, PMF.bind_map, PMF.bind_bind]
    congr 1
    funext e
    cases e
    · simp [repairFirst]
    · simp [Operations.prepared, PMF.bind_bind, PMF.bind_map, Function.comp_def, repairFirst]

abbrev Logged (d padded estimates seeds indices fingerprints : ℕ) :=
  Memory d × Kernel.Log (padded := padded) (Outcome := Outcome estimates seeds indices fingerprints)

abbrev FullPair (d padded estimates seeds indices fingerprints : ℕ) :=
  PairRun (Logged d padded estimates seeds indices fingerprints)
    (Outcome estimates seeds indices fingerprints) (Final d estimates seeds)

/-- The only score of the two local records. It is applied after execution,
and does not control the physical measurements or repairs. -/
def pairGood (c : Fin padded) (first : Outcome estimates seeds indices fingerprints)
    (last : Observed seeds indices fingerprints) : Prop :=
  let z := R.positive c first
  let z' := R.positiveObserved c last
  z ≠ none ∧ z' ≠ none ∧ z ≠ z'

omit [Nonempty (Fin seeds)] in
theorem pairGood_iff_distinct {T : ℕ} (tape : Fin T → Fin padded)
    (out : Fin T → Outcome estimates seeds indices fingerprints) (i j : Fin T) (c : Fin padded)
    (order : i < j) (real : c.val < sites) (hi : tape i = c) (hj : tape j = c) :
    pairGood R c (out i) (Operations.observed (out j)) ↔
      DistinctPair (trace (sites := sites) R.positive tape out) i j := by
  unfold pairGood DistinctPair source
  have first : trace (sites := sites) R.positive tape out i =
      (R.positive c (out i)).map (fun z => ((⟨c.val,real⟩ : Fin sites),z)) := by
    simp only [trace, hi, dite_eq_left real]
  have last : trace (sites := sites) R.positive tape out j =
      (R.positive c (out j)).map (fun z => ((⟨c.val,real⟩ : Fin sites),z)) := by
    simp only [trace, hj, dite_eq_left real]
  rw [first,last]
  change (R.positive c (out i) ≠ none ∧ R.positive c (out j) ≠ none ∧
    R.positive c (out i) ≠ R.positive c (out j)) ↔ _
  cases R.positive c (out i) <;> cases R.positive c (out j) <;> simp [order]

structure Sample (T d padded estimates seeds indices fingerprints : ℕ) where
  slots : Fin T × Fin T
  site : Fin padded
  schedule : Fin T → Fin padded
  chosen : FullPair d padded estimates seeds indices fingerprints

/-- Sample both slots and the source before the recorder starts. Retain
the forced schedule and both actual checkpoints on the valid branch. -/
def sampledFull (s : Memory d) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    PMF (Option (Sample T d padded estimates seeds indices fingerprints)) :=
  (PMF.uniformOfFintype (Fin T × Fin T)).bind fun ij =>
    (PMF.uniformOfFintype (Fin padded)).bind fun c =>
      if ij.1 < ij.2 ∧ c.val < sites then
        (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
          let fixed := force tape ij.1 ij.2 c
          (pairTo R.kernel.logged (fun p _ => terminal R p.1) (s,[]) T fixed ij.1 ij.2).map
            (Option.map fun pair => ⟨ij,c,fixed,pair⟩)
      else PMF.pure none

omit [Nonempty (Fin seeds)] in
def score {T : ℕ} : Option (Sample T d padded estimates seeds indices fingerprints) → Bool
  | none => false
  | some p => decide (pairGood R p.site p.chosen.first (terminalRead R p.site p.chosen.last))

private theorem projected_pair (s : Memory d) {T : ℕ} (fixed : Fin T → Fin padded)
    (i j : Fin T) (c : Fin padded) (order : i < j) (hj : fixed j = c) :
    (pairTo R.kernel.logged (fun p _ => terminal R p.1) (s,[]) T fixed i j).map
      (Option.map (PairRun.mapLast (terminalRead R c))) =
    ((R.kernel.logged.run (s,[]) T fixed).map (fun out => some
      (⟨R.kernel.logged.before (s,[]) fixed out i,out i,
        R.kernel.logged.before (s,[]) fixed out j,out j⟩ :
        PairRun (Logged d padded estimates seeds indices fingerprints)
          (Outcome estimates seeds indices fingerprints) (Outcome estimates seeds indices fingerprints)))).map
      (Option.map (PairRun.mapLast Operations.observed)) := by
  let K := R.kernel.logged
  have term (p : Logged d padded estimates seeds indices fingerprints) :
      (terminal R p.1).map (terminalRead R c) = (K.draw p (fixed j)).map Operations.observed := by
    rw [hj]
    exact terminal_observed R p.1 c
  rw [pairTo_mapLast _ _ (fun p k => (K.draw p k).map Operations.observed) _ _ _ _ _ term,
    ← pairTo_mapLast K K.draw (fun p k => (K.draw p k).map Operations.observed)
      Operations.observed (s,[]) fixed i j (fun _ => rfl), pairTo_draw _ _ _ _ _ order]

theorem sampledPair_eq_actual (s : Memory d) (T : ℕ)
    [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    (sampledFull R s T).map (score R) = R.sampledPair s T := by
  unfold sampledFull Operations.sampledPair
  simp only [PMF.map_bind]
  congr 1
  funext ij
  congr 1
  funext c
  by_cases valid : ij.1 < ij.2 ∧ c.val < sites
  · simp only [ite_eq_left valid, PMF.map_bind]
    congr 1
    funext tape
    let fixed := force tape ij.1 ij.2 c
    have hi : fixed ij.1 = c := by simp [fixed, force, Function.update_of_ne (ne_of_lt valid.1)]
    have hj : fixed ij.2 = c := by simp [fixed, force]
    let test : Option (PairRun (Logged d padded estimates seeds indices fingerprints)
        (Outcome estimates seeds indices fingerprints) (Observed seeds indices fingerprints)) → Bool
      | none => false
      | some r => decide (pairGood R c r.first r.last)
    have eq := congrArg (PMF.map test) (projected_pair R s fixed ij.1 ij.2 c valid.1 hj)
    simp only [PMF.map_comp] at eq ⊢
    convert eq using 2
    · funext r
      cases r <;> rfl
    · funext out
      simpa only [Function.comp_apply, Option.map_some, PairRun.mapLast, test] using
        congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
          (propext (pairGood_iff_distinct R fixed out ij.1 ij.2 c valid.1 valid.2 hi hj).symm)
  · simp [valid, score, PMF.pure_map]

structure Prefix (T d padded estimates seeds indices fingerprints : ℕ) where
  slots : Fin T × Fin T
  site : Fin padded
  schedule : Fin T → Fin padded
  checkpoint : Logged d padded estimates seeds indices fingerprints

def Sample.prefix {T : ℕ} (sample : Sample T d padded estimates seeds indices fingerprints) :
    Prefix T d padded estimates seeds indices fingerprints :=
  ⟨sample.slots,sample.site,sample.schedule,sample.chosen.beforeFirst⟩

/-- The slot choices, selected source and the checkpoint at the first
opening are prepared independently of the extractor's target. -/
def sampledPrefix (s : Memory d) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    PMF (Option (Prefix T d padded estimates seeds indices fingerprints)) :=
  (PMF.uniformOfFintype (Fin T × Fin T)).bind fun ij =>
    (PMF.uniformOfFintype (Fin padded)).bind fun c =>
      if ij.1 < ij.2 ∧ c.val < sites then
        (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
          (R.kernel.logged.checkpoint (s,[]) T tape ij.1).map fun checkpoint =>
            some ⟨ij,c,force tape ij.1 ij.2 c,checkpoint⟩
      else PMF.pure none

theorem sampledFull_prefix (s : Memory d) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    (sampledFull R s T).map (Option.map Sample.prefix) = sampledPrefix R s T := by
  unfold sampledFull sampledPrefix
  simp only [PMF.map_bind]
  congr 1
  funext ij
  congr 1
  funext c
  by_cases valid : ij.1 < ij.2 ∧ c.val < sites
  · simp only [ite_eq_left valid, PMF.map_bind]
    congr 1
    funext tape
    let K := R.kernel.logged
    let fixed := force tape ij.1 ij.2 c
    have h := pairTo_first_checkpoint K (fun p _ => terminal R p.1)
      (s,[]) fixed ij.1 ij.2 valid.1
    rw [checkpoint_force K (s,[]) tape ij.1 ij.2 c valid.1] at h
    have tagged := congrArg (PMF.map (Option.map
      (fun p : Logged d padded estimates seeds indices fingerprints =>
        (⟨ij,c,fixed,p⟩ : Prefix T d padded estimates seeds indices fingerprints)))) h
    simpa only [PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Sample.prefix] using tagged
  · simp [valid, PMF.pure_map]

/-- Independent target sampling commutes with the actual prefix experiment.
The valid branch already contains the chosen source and the retained log. -/
theorem sampledPrefix_target (s : Memory d) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)]
    {V : Type} (target : PMF V) :
    (sampledPrefix R s T).bind (fun p => target.map (p, ·)) =
      target.bind (fun v => (sampledPrefix R s T).map (·,v)) :=
  PMF.bind_comm _ _ _

end Recorder

section CHVReadout

open Matrix

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

abbrev Witness (seeds d : ℕ) := Fin seeds × Fin d
abbrev Observation (seeds fingerprints : ℕ) := Fin seeds × Fin fingerprints

/-- The public observation carries the fresh fingerprint seed. The full
witness includes the basis row, which is retained through the first readout. -/
def fingerprintObservation (c : Fin sites) (w : Witness seeds d) : Observation seeds fingerprints :=
  (w.1,R.fingerprint w.1 (R.image c w.2))

def basisOpening (c : Fin sites) (w : Witness seeds d) :
    TerminalWitness.Opening (Fin indices) (Witness seeds d) :=
  ⟨R.accepted w.2, R.index c w.2, w⟩

def good (c : Fin sites) (z : Fin indices) (y : Observation seeds fingerprints) : Prop :=
  y.2 ∈ (R.heavy c z).image (R.fingerprint y.1)

theorem read_iff_record (cp : Fin padded) (real : cp.val < sites)
    (g : Fin seeds) (w : Fin d) (z : Fin indices) (f : Fin fingerprints) :
    R.read cp g w = some (z,f) ↔
      TerminalWitness.observe (fingerprintObservation R ⟨cp.val,real⟩)
          (basisOpening R ⟨cp.val,real⟩ (g,w)) = ⟨true,z,(g,f)⟩ := by
  cases verified : R.accepted w <;>
    simp [Operations.read, real, verified, TerminalWitness.observe, basisOpening, fingerprintObservation]

/-- The actual first readout and CHV record project onto exactly the same
amplitudes, including every coordinate of a spectator reference. -/
theorem first_recordState (cp : Fin padded) (real : cp.val < sites)
    (g : Fin seeds) (z : Fin indices) (f : Fin fingerprints) {r : ℕ}
    (ψ : TerminalWitness.State (Fin d × Fin r)) :
    TerminalWitness.recordState
      (fun p : Fin d × Fin r => basisOpening R ⟨cp.val,real⟩ (g,p.1))
      (fingerprintObservation R ⟨cp.val,real⟩) ⟨true,z,(g,f)⟩ ψ =
      WithLp.toLp 2 (fun p : Fin d × Fin r => if R.read cp g p.1 = some (z,f) then ψ p else 0) := by
  unfold TerminalWitness.recordState
  congr 1
  funext p
  by_cases h : R.read cp g p.1 = some (z,f)
  · simp [h,(read_iff_record R cp real g p.1 z f).mp h]
  · have h' := mt (read_iff_record R cp real g p.1 z f).mpr h
    simp [h,h']

/-- The native instrument's Born block is the outer product of the
coarsely projected CHV vector. No witness coordinates are dephased. -/
theorem first_coarse_branch (cp : Fin padded) (real : cp.val < sites)
    (g : Fin seeds) (z : Fin indices) (f : Fin fingerprints) {r : ℕ}
    (ψ : TerminalWitness.State (Fin d × Fin r)) :
    let ρ := Matrix.vecMulVec (fun p => ψ p) (fun p => star (ψ p))
    let χ := TerminalWitness.recordState
      (fun p : Fin d × Fin r => basisOpening R ⟨cp.val,real⟩ (g,p.1))
      (fingerprintObservation R ⟨cp.val,real⟩) ⟨true,z,(g,f)⟩ ψ
    (Quantum.measure (R.read cp g)).branch (some (z,f)) ρ =
      Matrix.vecMulVec (fun p => χ p) (fun p => star (χ p)) := by
  dsimp only
  rw [first_recordState R cp real g z f]
  let D : Operator d := Matrix.diagonal fun i =>
    if R.read cp g i = some (z,f) then 1 else 0
  let δ : Fin d × Fin r → ℂ := fun p => if R.read cp g p.1 = some (z,f) then 1 else 0
  have lift : extendReference d r D = Matrix.diagonal δ := by
    change D ⊗ₖ (1 : Operator r) = _
    ext ⟨i,u⟩ ⟨j,v⟩ : 1
    by_cases hi : i = j <;> by_cases hu : u = v <;>
      simp [D, δ, hi, hu]
  change (∑ _ : Fin 1, extendReference d r D * _ * (extendReference d r D)ᴴ) = _
  rw [Fintype.sum_unique, lift, Matrix.diagonal_conjTranspose]
  ext p q : 1
  by_cases hp : R.read cp g p.1 = some (z,f) <;>
    by_cases hq : R.read cp g q.1 = some (z,f) <;>
      simp [δ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMulVec, hp, hq]

def coarseRecord : Outcome estimates seeds indices fingerprints →
    Option (TerminalWitness.Record (Fin indices) (Observation seeds fingerprints))
  | some (_,g,some (z,f),_) => some ⟨true,z,(g,f)⟩
  | _ => none

def fullOpening (c : Fin sites) : Final d estimates seeds →
    Option (TerminalWitness.Opening (Fin indices) (Witness seeds d))
  | none => none
  | some (_,g,w) => some (basisOpening R c (g,w))

/-- CHV's target-free two-opening test reads the coarse first record and
the full terminal witness under the same injective IH labels. -/
def openingPair {L : Type} (c : Fin sites) (label : Fin indices → L)
    (first : Outcome estimates seeds indices fingerprints) (last : Final d estimates seeds) : Prop :=
  match coarseRecord first, fullOpening R c last with
  | some a, some b => a.valid = true ∧ b.valid = true ∧ label a.index ≠ label b.index ∧
      good R c a.index a.observed ∧ good R c b.index (fingerprintObservation R c b.witness)
  | _, _ => False

/-- The native IH codec can identify the actual local test with a fixed
public relation on encoded labels. This condition is pointwise. -/
theorem openingPair_publicGood {L : Type} (c : Fin sites) (label : Fin indices → L)
    (Good : L → Observation seeds fingerprints → Prop)
    (codec : ∀ z y, Good (label z) y ↔ good R c z y)
    (first : Outcome estimates seeds indices fingerprints) (last : Final d estimates seeds) :
    openingPair R c label first last ↔
      match coarseRecord first, fullOpening R c last with
      | some a, some b => a.valid = true ∧ b.valid = true ∧ label a.index ≠ label b.index ∧
          Good (label a.index) a.observed ∧ Good (label b.index) (fingerprintObservation R c b.witness)
      | _, _ => False := by
  unfold openingPair
  cases coarseRecord first <;> cases fullOpening R c last <;> simp [codec]

theorem pairGood_iff_openingPair {L : Type} (cp : Fin padded) (real : cp.val < sites)
    (label : Fin indices → L) (injective : Function.Injective label)
    (first : Outcome estimates seeds indices fingerprints) (last : Final d estimates seeds) :
    pairGood R cp first (terminalRead R cp last) ↔
      openingPair R ⟨cp.val,real⟩ label first last := by
  cases first with
  | none =>
    simp [pairGood, Operations.positive, Operations.observed, Operations.positiveObserved, openingPair, coarseRecord]
  | some first =>
    rcases first with ⟨e,g,rec,ok⟩
    cases rec with
    | none =>
      simp [pairGood, Operations.positive, Operations.observed, Operations.positiveObserved, openingPair, coarseRecord]
    | some rec =>
      obtain ⟨z,f⟩ := rec
      cases last with
      | none => simp [pairGood, Operations.positiveObserved, terminalRead, openingPair, coarseRecord, fullOpening]
      | some last =>
        obtain ⟨e',g',w⟩ := last
        by_cases accepted : R.accepted w = true
        · by_cases first : f ∈ (R.heavy ⟨cp.val,real⟩ z).image (R.fingerprint g)
          · by_cases last : R.fingerprint g' (R.image ⟨cp.val,real⟩ w) ∈
              (R.heavy ⟨cp.val,real⟩ (R.index ⟨cp.val,real⟩ w)).image (R.fingerprint g') <;>
              simp [pairGood, Operations.positive, Operations.observed, Operations.positiveObserved,
                Operations.read, terminalRead, openingPair, coarseRecord, fullOpening, basisOpening,
                fingerprintObservation, good, real, accepted, first, last, injective.eq_iff, Fin.val_inj]
          · simp [pairGood, Operations.positive, Operations.observed, Operations.positiveObserved,
              Operations.read, terminalRead, openingPair, coarseRecord, fullOpening, basisOpening,
              fingerprintObservation, good, real, accepted, first]
        · simp [pairGood, Operations.positive, Operations.observed, Operations.positiveObserved,
            Operations.read, terminalRead, openingPair, coarseRecord, fullOpening, basisOpening,
            real, accepted]

def chvScore {L : Type} {T : ℕ}
    (label : Prefix T d padded estimates seeds indices fingerprints → Fin indices → L) :
    Option (Sample T d padded estimates seeds indices fingerprints) → Bool
  | none => false
  | some p =>
    if real : p.site.val < sites then
      decide (openingPair R ⟨p.site.val,real⟩ (label p.prefix) p.chosen.first p.chosen.last)
    else false

/-- The physical sampler, with the CHV test applied only to its returned
records, has exactly the original pair success law. Forcing retains the
public label map and no full first witness is read. -/
theorem sampledPair_eq_chvScore [Nonempty (Fin seeds)] {L : Type} (s : Memory d) (T : ℕ)
    [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (label : Prefix T d padded estimates seeds indices fingerprints → Fin indices → L)
    (injective : ∀ p, Function.Injective (label p)) :
    (sampledFull R s T).map (chvScore R label) = R.sampledPair s T := by
  rw [← sampledPair_eq_actual]
  unfold sampledFull
  simp only [PMF.map_bind]
  congr 1
  funext ij
  congr 1
  funext c
  by_cases valid : ij.1 < ij.2 ∧ c.val < sites
  · simp only [ite_eq_left valid, PMF.map_bind]
    congr 1
    funext tape
    simp only [PMF.map_comp]
    congr 1
    funext pair
    rcases pair with _ | pair
    · rfl
    · simp only [Function.comp_def, Option.map_some, chvScore, dite_eq_left valid.2, score]
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
        (propext (pairGood_iff_openingPair R c valid.2 _ (injective _) pair.first pair.last).symm)
  · simp [valid, PMF.pure_map, chvScore, score]

end CHVReadout
end
end OwfCommit.NativeSourcePair
