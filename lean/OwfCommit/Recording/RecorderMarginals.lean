import OwfCommit.Quantum.InstrumentComposition
import OwfCommit.Recording.LeafOpeningCoverage
import OwfCommit.Recording.RecorderInstrument
import OwfCommit.Extraction.SecondPhaseRawCut
import OwfCommit.Recording.SourceRecordCounting
import OwfCommit.Recording.SourceStopExecution
import OwfCommit.Opening.WitnessDecoration

/-!
# Checkpoint marginals for the source recording reduction

The branch blocks retain the weight of the original source checkpoint. Root paths
can be projected onto a uniform stopping slot before or after taking traces.
-/

namespace OwfCommit.RecorderMarginals

open ClassicalInteraction InstrumentComposition RecordingCoverage SourceRecordCounting
open scoped Classical ComplexOrder ENNReal

noncomputable section

variable {d r : ℕ}

def scoreMass {A : Type} [Fintype A] (I : Instrument A d)
    (ρ : JointOperator d r) (score : A → ℝ) : ℝ :=
  ∑ a, (I.branch a ρ).trace.re * score a

theorem scoreMass_const {A : Type} [Fintype A] (I : Instrument A d)
    (ρ : JointOperator d r) (v : ℝ) : scoreMass I ρ (fun _ => v) = ρ.trace.re * v := by
  rw [scoreMass, ← Finset.sum_mul, ← Complex.re_sum, I.sum_branch_trace]

/-- The continuation starts in a subnormalized checkpoint block. No normalization
    or choice of a state at zero weight is needed. -/
def eventMass {A : Type} [Fintype A] (I : Instrument A d)
    (ρ : JointOperator d r) (event : A → Prop) : ℝ := by
  classical exact ∑ a, if event a then (I.branch a ρ).trace.re else 0

theorem eventMass_nonneg {A : Type} [Fintype A] (I : Instrument A d)
    {ρ : JointOperator d r} (hρ : ρ.PosSemidef) (event : A → Prop) :
    0 ≤ eventMass I ρ event := by
  unfold eventMass
  exact Finset.sum_nonneg fun a _ => by
    split
    · exact (Complex.nonneg_iff.mp (I.branch_pos a hρ).trace_nonneg).1
    · exact le_rfl

theorem eventMass_mono {A : Type} [Fintype A] (I : Instrument A d)
    {ρ : JointOperator d r} (hρ : ρ.PosSemidef) {E F : A → Prop}
    (h : ∀ a, E a → F a) : eventMass I ρ E ≤ eventMass I ρ F := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro a _
  by_cases hE : E a
  · simp [hE, h a hE]
  · by_cases hF : F a
    · simpa [hE, hF] using (Complex.nonneg_iff.mp (I.branch_pos a hρ).trace_nonneg).1
    · simp [hE, hF]

theorem eventMass_congr_trace {A : Type} [Fintype A] (I J : Instrument A d)
    (ρ : JointOperator d r) (h : ∀ a, (I.branch a ρ).trace = (J.branch a ρ).trace)
    (event : A → Prop) : eventMass I ρ event = eventMass J ρ event := by
  simp only [eventMass, h]

/-- Reading a classical label is a genuine continuation of the same instrument. -/
def readout {A O : Type} [Fintype A] [Fintype O]
    (I : Instrument A d) (read : A → O) : Instrument O d :=
  thenBranch I (fun a => sample (PMF.pure (read a)) d)

theorem readout_branch {A O : Type} [Fintype A] [Fintype O]
    (I : Instrument A d) (read : A → O) (ρ : JointOperator d r) (o : O) :
    (readout I read).branch o ρ = ∑ a, if read a = o then I.branch a ρ else 0 := by
  classical
  rw [readout, thenBranch_branch]
  apply Finset.sum_congr rfl
  intro a _
  rw [sample_branch]
  by_cases h : o = read a
  · subst o
    simp [PMF.pure_apply]
  · simp [PMF.pure_apply, h, Ne.symm h]

theorem eventMass_readout {A O : Type} [Fintype A] [Fintype O]
    (I : Instrument A d) (read : A → O) (ρ : JointOperator d r) (event : O → Prop) :
    eventMass (readout I read) ρ event = eventMass I ρ (event ∘ read) := by
  classical
  unfold eventMass
  calc
    _ = ∑ o, ∑ a, if event o ∧ read a = o then (I.branch a ρ).trace.re else 0 := by
      apply Finset.sum_congr rfl
      intro o _
      by_cases he : event o
      · simp only [he, true_and, ite_true, readout_branch, Matrix.trace_sum, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : read a = o <;> simp [h]
      · simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (read a)]
      · simp
      · intro o _ ho
        simp [Ne.symm ho]
      · simp

theorem eventMass_mix {C A : Type} [Fintype C] [Fintype A] (μ : PMF C)
    (next : C → Instrument A d) (ρ : JointOperator d r) (event : A → Prop) :
    eventMass (mix μ next) ρ event = ∑ c, (μ c).toReal * eventMass (next c) ρ event := by
  classical
  calc
    _ = ∑ a, ∑ c, (μ c).toReal * if event a then ((next c).branch a ρ).trace.re else 0 := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : event a <;>
        simp [he, mix_branch, Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul,
          Complex.real_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, eventMass]

/-- Pick a uniform root slot independently and read the virtual trial at that slot. -/
def stopReadout {L O : Type} [Fintype L] [Fintype O] {W : ℕ} [NeZero W]
    (I : Instrument L d) (read : L → Fin W → O) : Instrument O d :=
  mix (PMF.uniformOfFintype (Fin W)) (fun j => readout I (fun l => read l j))

theorem eventMass_stopReadout {L O : Type} [Fintype L] [Fintype O] {W : ℕ} [NeZero W]
    (I : Instrument L d) (read : L → Fin W → O) (ρ : JointOperator d r) (event : O → Prop) :
    eventMass (stopReadout I read) ρ event =
      (∑ j, eventMass I ρ (fun l => event (read l j))) / (W : ℝ) := by
  simp only [stopReadout, eventMass_mix, eventMass_readout,
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The module uses the saved history on the original source state, including
    the selected source stopping iteration and each list at that point. -/
structure Checkpoints (C : Type) [Fintype C] (T d r : ℕ) where
  block : Fin T → C → JointOperator d r
  block_pos : ∀ t c, (block t c).PosSemidef

def Checkpoints.ofInstrument {C : Type} [Fintype C] {T : ℕ}
    (ρ : JointOperator d r) (hρ : ρ.PosSemidef) (stop : Fin T → Instrument C d) :
    Checkpoints C T d r where
  block t c := (stop t).branch c ρ
  block_pos t c := (stop t).branch_pos c hρ

def Checkpoints.ofWeighted {C : Type} [Fintype C] {T : ℕ}
    (p : Fin T → C → ℝ) (hp : ∀ t c, 0 ≤ p t c)
    (state : Fin T → C → JointOperator d r) (hstate : ∀ t c, (state t c).PosSemidef) :
    Checkpoints C T d r where
  block t c := p t c • state t c
  block_pos t c := (hstate t c).smul (hp t c)

theorem eventMass_smul {O : Type} [Fintype O] (I : Instrument O d)
    (p : ℝ) (ρ : JointOperator d r) (event : O → Prop) :
    eventMass I (p • ρ) event = p * eventMass I ρ event := by
  classical
  unfold eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : event o <;> simp [h, branch_smul, Matrix.trace_smul, Complex.real_smul]

/-- A miss reads the same decoded opening, its true source index and its
    heaviness at that source, before looking in the saved checkpoint list. -/
structure LeafTest (C X : Type) (sites : ℕ) where
  saved : C → Fin sites → Finset ℕ
  heavy : X → Fin sites → Prop
  index : X → Fin sites → ℕ

def LeafTest.miss {C X O : Type} {sites : ℕ} (D : LeafTest C X sites)
    (decode : O → Option X) (c : C) (i : Fin sites) (o : O) : Prop :=
  ∃ x, decode o = some x ∧ D.heavy x i ∧ D.index x i ∉ D.saved c i

def LeafTest.heavySites {C X O : Type} {sites : ℕ} (D : LeafTest C X sites)
    (decode : O → Option X) (o : O) : Finset (Fin sites) :=
  (decode o).elim ∅ (fun x => Finset.univ.filter (D.heavy x))

def LeafTest.listedSites {C X O : Type} {sites : ℕ} (D : LeafTest C X sites)
    (decode : O → Option X) (c : C) (o : O) : Finset (Fin sites) :=
  (decode o).elim ∅ (fun x => Finset.univ.filter fun i => D.index x i ∈ D.saved c i)

theorem LeafTest.miss_iff {C X O α : Type} {sites : ℕ} (D : LeafTest C X sites)
    (decode : O → Option X) (value : X → α) (c : C) (i : Fin sites) (o : O) :
    D.miss decode c i o ↔ (decode o).map value ≠ none ∧
      i ∈ D.heavySites decode o ∧ i ∉ D.listedSites decode c o := by
  cases h : decode o <;> simp [LeafTest.miss, LeafTest.heavySites, LeafTest.listedSites, h]

/-- Mass, summed over sources, of a fresh probe at the original source checkpoint. -/
def freshMissAt {C X O : Type} [Fintype C] [Fintype O] {T sites : ℕ}
    (Q : Checkpoints C T d r) (D : LeafTest C X sites) (decode : O → Option X)
    (probe : C → Instrument O d) (t : Fin T) : ℝ :=
  ∑ c, ∑ i, eventMass (probe c) (Q.block t c) (D.miss decode c i)

theorem freshMissAt_ofWeighted {C X O : Type} [Fintype C] [Fintype O] {T sites : ℕ}
    (p : Fin T → C → ℝ) (hp : ∀ t c, 0 ≤ p t c) (state : Fin T → C → JointOperator d r)
    (hstate : ∀ t c, (state t c).PosSemidef) (D : LeafTest C X sites) (decode : O → Option X)
    (probe : C → Instrument O d) (t : Fin T) :
    freshMissAt (Checkpoints.ofWeighted p hp state hstate) D decode probe t =
      ∑ c, p t c * ∑ i, eventMass (probe c) (state t c) (D.miss decode c i) := by
  simp only [freshMissAt, Checkpoints.ofWeighted, eventMass_smul, Finset.mul_sum]

/-- A virtual run stores every root trial. Its trace includes the prior independent
    source stopping choice with its original weight. -/
def liveWeight {C L : Type} [Fintype C] [Fintype L] {T : ℕ}
    (Q : Checkpoints C T d r) (live : C → Instrument L d) (z : Fin T × C × L) : ℝ :=
  ((live z.2.1).branch z.2.2 (Q.block z.1 z.2.1)).trace.re / (T : ℝ)

theorem liveWeight_nonneg {C L : Type} [Fintype C] [Fintype L] {T : ℕ}
    (Q : Checkpoints C T d r) (live : C → Instrument L d) (z : Fin T × C × L) :
    0 ≤ liveWeight Q live z :=
  div_nonneg (Complex.nonneg_iff.mp ((live z.2.1).branch_pos z.2.2
    (Q.block_pos z.1 z.2.1)).trace_nonneg).1 (Nat.cast_nonneg _)

theorem live_source_marginals_eq {C L O X : Type} [Fintype C] [Fintype L] [Fintype O]
    {T W sites : ℕ} [NeZero W] (Q : Checkpoints C T d r) (D : LeafTest C X sites)
    (live : C → Instrument L d) (read : L → Fin W → O) (decode : O → Option X) :
    (∑ i, uniformStopMass (liveWeight Q live)
      (fun z j => D.miss decode z.2.1 i (read z.2.2 j))) =
      (∑ t, freshMissAt Q D decode (fun c => stopReadout (live c) read) t) / (T : ℝ) := by
  classical
  let mass (i : Fin sites) (j : Fin W) (t : Fin T) (c : C) :=
    eventMass (live c) (Q.block t c) (fun l => D.miss decode c i (read l j))
  have fixedSlot (i : Fin sites) (j : Fin W) :
      (∑ z : Fin T × C × L, if D.miss decode z.2.1 i (read z.2.2 j)
        then liveWeight Q live z else 0) = (∑ t, ∑ c, mass i j t c) / (T : ℝ) := by
    simp only [Fintype.sum_prod_type, mass, eventMass, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun l _ => ?_
    by_cases h : D.miss decode c i (read l j) <;> simp [h, liveWeight]
  have perSource (i : Fin sites) : uniformStopMass (liveWeight Q live)
      (fun z j => D.miss decode z.2.1 i (read z.2.2 j)) =
      (∑ t, ∑ c, eventMass (stopReadout (live c) read) (Q.block t c) (D.miss decode c i)) /
        (T : ℝ) := by
    calc
      _ = ((∑ j, ∑ t, ∑ c, mass i j t c) / (T : ℝ)) / (W : ℝ) := by
        simp only [uniformStopMass, fixedSlot, Finset.sum_div]
      _ = ((∑ t, ∑ c, ∑ j, mass i j t c) / (W : ℝ)) / (T : ℝ) := by
        rw [div_div, div_div, mul_comm (T : ℝ)]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := by simp only [eventMass_stopReadout, mass, Finset.sum_div]
  simp_rw [perSource, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem uniformStopMass_equiv {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {W : ℕ} (e : Ω ≃ Ξ)
    (p : Ξ → ℝ) (E : Ξ → Fin W → Prop) :
    uniformStopMass (p ∘ e) (fun ω j => E (e ω) j) = uniformStopMass p E := by
  classical
  unfold uniformStopMass
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact e.sum_comp (fun x => if E x j then p x else 0)

/-- These are the events used by `LeafOpeningCover.sourceMarginals`. The
    stop-law input connects the source recorder's per-slot statistic to the fresh
    instrument evaluated on its actual checkpoint blocks. -/
theorem live_sourceMarginals {C L O X α : Type} [Fintype C] [Fintype L] [Fintype O]
    {W : ℕ} [NeZero W] {leafSample trials pair : ℝ}
    (S : SourceRecordingAt leafSample trials pair) (Q : Checkpoints C S.slots d r)
    (D : LeafTest C X S.sources) (live : C → Instrument L d) (read : L → Fin W → O)
    (decode : O → Option X) (value : X → α) (fresh : C → Instrument O d)
    (probe_trace : ∀ c (ρ : JointOperator d r) o,
      ((stopReadout (live c) read).branch o ρ).trace = ((fresh c).branch o ρ).trace)
    (source_stop : ∀ t, S.heavyMiss t = freshMissAt Q D decode fresh t) :
    (∑ i, uniformStopMass (liveWeight Q live) (fun z j =>
      (decode (read z.2.2 j)).map value ≠ none ∧ i ∈ D.heavySites decode (read z.2.2 j) ∧
        i ∉ D.listedSites decode z.2.1 (read z.2.2 j))) ≤ S.leafMiss := by
  classical
  have hevent (i : Fin S.sources) : (fun (z : Fin S.slots × C × L) (j : Fin W) =>
      (decode (read z.2.2 j)).map value ≠ none ∧ i ∈ D.heavySites decode (read z.2.2 j) ∧
        i ∉ D.listedSites decode z.2.1 (read z.2.2 j)) =
      (fun z j => D.miss decode z.2.1 i (read z.2.2 j)) := by
    funext z j
    exact propext (D.miss_iff decode value z.2.1 i (read z.2.2 j)).symm
  simp_rw [hevent]
  rw [live_source_marginals_eq, S.stopLaw]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [source_stop t]
  unfold freshMissAt
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  exact eventMass_congr_trace _ _ _ (probe_trace c (Q.block t c)) _

section VirtualRoot

open RecorderInstrument

variable {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A]

/-- Read the chronological history before a slot and the coarse record at that slot.
    A suffix of the live path is discarded without any additional measurement. -/
def atPrefixRecord : (W : ℕ) → (j : Fin W) → History E A W → History E A j.val × E × Option A
  | 0, j, _ => j.elim0
  | W+1, j, (first, rest) => Fin.cases (motive := fun j => History E A j.val × E × Option A)
      ((),first) (fun k => let earlier := atPrefixRecord W k rest; ((first,earlier.1),earlier.2)) j

private theorem cycles_succ_score (P : Plan Ω E A d) (ω : Ω) (k : ℕ) (ρ : JointOperator d r)
    (score : History E A (k+1) → ℝ) :
    scoreMass (P.runCycles ω (k+1)) ρ score = ∑ c : E × Option A,
      scoreMass (P.runCycles ω k) ((P.cycle ω).branch c ρ) (fun h => score (c,h)) := by
  unfold scoreMass
  change (∑ x : (E × Option A) × History E A k,
    ((P.runCycles ω (k+1)).branch x ρ).trace.re * score x) = _
  rw [Fintype.sum_prod_type]
  simp only [P.prefix_succ_branch]

private theorem lookaheadAt_score (P : Plan Ω E A d) (ω : Ω) (j : ℕ) (ρ : JointOperator d r)
    (score : History E A j × E × Option A → ℝ) :
    scoreMass (P.lookaheadAt ω j) ρ score = ∑ h : History E A j,
      scoreMass (P.terminal ω) ((P.runCycles ω j).branch h ρ) (fun p => score (h,p)) := by
  unfold scoreMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨e,a⟩
  rw [P.lookaheadAt_branch]

private theorem zero_lookaheadAt_score (P : Plan Ω E A d) (ω : Ω) (ρ : JointOperator d r)
    (score : History E A 0 × E × Option A → ℝ) :
    scoreMass (P.lookaheadAt ω 0) ρ score = scoreMass (P.terminal ω) ρ (fun p => score ((),p)) := by
  rw [lookaheadAt_score]
  change (∑ _ : Unit, scoreMass (P.terminal ω) ((P.runCycles ω 0).branch () ρ)
    (fun p => score ((),p))) = _
  simp only [P.prefix_zero_branch, Fintype.sum_unique]

private theorem succ_lookaheadAt_score (P : Plan Ω E A d) (ω : Ω) (j : ℕ) (ρ : JointOperator d r)
    (score : History E A (j+1) × E × Option A → ℝ) :
    scoreMass (P.lookaheadAt ω (j+1)) ρ score = ∑ c : E × Option A,
      scoreMass (P.lookaheadAt ω j) ((P.cycle ω).branch c ρ) (fun t => score ((c,t.1),t.2)) := by
  simp only [lookaheadAt_score]
  change (∑ x : (E × Option A) × History E A j,
    scoreMass (P.terminal ω) ((P.runCycles ω (j+1)).branch x ρ) (fun p => score (x,p))) = _
  rw [Fintype.sum_prod_type]
  simp only [P.prefix_succ_branch]

/-- A virtual complete coarse path and the actually stopped probe have the same
    score on the past, saved estimate, and coarse trial outcome of any fixed slot. -/
theorem joint_prefix_score (P : Plan Ω E A d) (ω : Ω) (W : ℕ) (j : Fin W)
    (ρ : JointOperator d r) (score : History E A j.val × E × Option A → ℝ) :
    scoreMass (P.runCycles ω W) ρ (fun h => score (atPrefixRecord W j h)) =
      scoreMass (P.lookaheadAt ω j.val) ρ score := by
  induction W generalizing ρ with
  | zero => exact j.elim0
  | succ W ih =>
    revert score
    refine Fin.cases (motive := fun j => ∀ score : History E A j.val × E × Option A → ℝ,
      scoreMass (P.runCycles ω (W+1)) ρ (fun h => score (atPrefixRecord (W+1) j h)) =
        scoreMass (P.lookaheadAt ω j.val) ρ score) ?_ (fun j => ?_) j
    · intro score
      change (History E A 0 × E × Option A → ℝ) at score
      change _ = scoreMass (P.lookaheadAt ω 0) ρ score
      rw [zero_lookaheadAt_score, cycles_succ_score]
      change (∑ c : E × Option A, scoreMass (P.runCycles ω W) ((P.cycle ω).branch c ρ)
        (fun _ => score ((),c))) = _
      simp only [scoreMass_const]
      unfold scoreMass
      apply Finset.sum_congr rfl
      intro c _
      rcases c with ⟨e,a⟩
      rw [P.cycle_branch_trace]
    · intro score
      change _ = scoreMass (P.lookaheadAt ω (j.val+1)) ρ score
      rw [succ_lookaheadAt_score, cycles_succ_score]
      apply Finset.sum_congr rfl
      intro c _
      exact ih j ((P.cycle ω).branch c ρ) (fun t => score ((c,t.1),t.2))

/-- Conditional classical law, with any harmless value on an impossible branch. -/
def normalizeMass {X : Type} [Fintype X] (q : X → ℝ) (fallback : X) (x : X) : ℝ :=
  if (∑ y, q y) = 0 then (if x = fallback then 1 else 0) else q x / (∑ y, q y)

theorem normalizeMass_total {X : Type} [Fintype X] (q : X → ℝ) (fallback : X) :
    ∑ x, normalizeMass q fallback x = 1 := by
  classical
  by_cases h : (∑ y, q y) = 0
  · simp [normalizeMass, h]
  · simp [normalizeMass, h, ← Finset.sum_div]

theorem normalizeMass_nonneg {X : Type} [Fintype X] {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (fallback x : X) : 0 ≤ normalizeMass q fallback x := by
  unfold normalizeMass
  split
  · split <;> norm_num
  · exact div_nonneg (hq x) (Finset.sum_nonneg fun x _ => hq x)

theorem sum_mul_normalizeMass {X : Type} [Fintype X] {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (fallback x : X) : (∑ y, q y) * normalizeMass q fallback x = q x := by
  classical
  by_cases hq' : (∑ y, q y) = 0
  · rw [hq', zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => hq y).mp hq' x (Finset.mem_univ x)).symm
  · simp [normalizeMass, hq', div_eq_mul_inv, mul_left_comm]

variable {X : Type} [Fintype X]

/-- Compute the fine-label mass inside a coarse output using the original checkpoint
    and the preceding coarse cycles. This is a classical decoration of one slot. -/
def fineFiber (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (forget : Option X → Option A) (ω : Ω) (j : ℕ) (ρ : JointOperator d r)
    (z : History E A j × E × Option A) (x : Option X) : ℝ :=
  if forget x = z.2.2 then
    ((fine ω).branch x ((P.estimate ω).branch z.2.1 ((P.runCycles ω j).branch z.1 ρ))).trace.re
  else 0

theorem fineFiber_nonneg (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (forget : Option X → Option A) (ω : Ω) (j : ℕ) {ρ : JointOperator d r}
    (hρ : ρ.PosSemidef) (z : History E A j × E × Option A) (x : Option X) :
    0 ≤ fineFiber P fine forget ω j ρ z x := by
  unfold fineFiber
  split
  · exact (Complex.nonneg_iff.mp ((fine ω).branch_pos x
      ((P.estimate ω).branch_pos z.2.1 ((P.runCycles ω j).branch_pos z.1 hρ))).trace_nonneg).1
  · exact le_rfl

/-- The compatibility check is local to a single measured trial and compares its
    outcome probabilities. Reversing and repairing the live branch remains coarse. -/
def RefinesTrial (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (forget : Option X → Option A) : Prop :=
  ∀ (ω : Ω) (ρ : JointOperator d r) (a : Option A),
    ((P.trial ω).branch a ρ).trace.re =
      ∑ x, if forget x = a then ((fine ω).branch x ρ).trace.re else 0

theorem refinesTrial_of_trace (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (forget : Option X → Option A)
    (law : ∀ (ω : Ω) (ρ : JointOperator d r) (a : Option A),
      ((P.trial ω).branch a ρ).trace =
        ∑ x, if forget x = a then ((fine ω).branch x ρ).trace else 0) :
    RefinesTrial (r := r) P fine forget := by
  intro ω ρ a
  rw [law, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : forget x = a <;> simp [h]

theorem fineFiber_sum (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (forget : Option X → Option A) (refines : RefinesTrial (r := r) P fine forget)
    (ω : Ω) (j : ℕ) (ρ : JointOperator d r) (z : History E A j × E × Option A) :
    (∑ x, fineFiber P fine forget ω j ρ z x) = ((P.lookaheadAt ω j).branch z ρ).trace.re := by
  rcases z with ⟨h,e,a⟩
  rw [P.lookaheadAt_branch, P.terminal_branch, refines]
  rfl

/-- At any one slot the decorated coarse virtual path has exactly the fine terminal
    expectation. The extension measures no fine label at earlier live slots. -/
theorem fine_slot_score (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (forget : Option X → Option A) (refines : RefinesTrial (r := r) P fine forget)
    (ω : Ω) (W : ℕ) (j : Fin W) (ρ : JointOperator d r) (hρ : ρ.PosSemidef)
    (score : Option X → ℝ) :
    scoreMass (P.runCycles ω W) ρ (fun h => ∑ x,
      normalizeMass (fineFiber P fine forget ω j.val ρ (atPrefixRecord W j h)) none x * score x) =
      ∑ h : History E A j.val, ∑ e : E,
        scoreMass (fine ω) ((P.estimate ω).branch e ((P.runCycles ω j.val).branch h ρ)) score := by
  let f (z : History E A j.val × E × Option A) := ∑ x,
    normalizeMass (fineFiber P fine forget ω j.val ρ z) none x * score x
  change scoreMass (P.runCycles ω W) ρ (fun h => f (atPrefixRecord W j h)) = _
  rw [joint_prefix_score P ω W j ρ f]
  have cancel (z : History E A j.val × E × Option A) (x : Option X) :
      ((P.lookaheadAt ω j.val).branch z ρ).trace.re *
        normalizeMass (fineFiber P fine forget ω j.val ρ z) none x =
      fineFiber P fine forget ω j.val ρ z x := by
    rw [← fineFiber_sum P fine forget refines]
    exact sum_mul_normalizeMass (fineFiber_nonneg P fine forget ω j.val hρ z) none x
  simp only [f, scoreMass, Finset.mul_sum, ← mul_assoc, cancel, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, Finset.sum_eq_single (forget x)]
  · simp [fineFiber]
  · intro a _ ha
    simp [fineFiber, Ne.symm ha]
  · simp

variable {C : Type} [Fintype C] {T W : ℕ} [NeZero W]

/-- The prepared root trial reads a fine witness at the terminal probe only. -/
def fineProbe (P : C → Plan Ω E A d) (fine : C → Ω → Instrument (Option X) d) (c : C) :
    Instrument (Ω × Option X) d :=
  readout ((P c).lookaheadFine W (fine c)) (fun z => (z.1,z.2.2.2.2))

private def fineSlotMass (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (j : ℕ) (ρ : JointOperator d r) (test : Ω × Option X → Prop) : ℝ :=
  ∑ ω, ∑ h : History E A j, ∑ e : E,
    scoreMass (fine ω) ((P.estimate ω).branch e ((P.runCycles ω j).branch h (P.root.branch ω ρ)))
      (fun x => if test (ω,x) then 1 else 0)

omit [Fintype C] in
theorem fineProbe_eventMass (P : C → Plan Ω E A d) (fine : C → Ω → Instrument (Option X) d)
    (c : C) (ρ : JointOperator d r) (test : Ω × Option X → Prop) :
    eventMass (fineProbe (W := W) P fine c) ρ test =
      (∑ j : Fin W, fineSlotMass (P c) (fine c) j.val ρ test) / (W : ℝ) := by
  classical
  rw [fineProbe, eventMass_readout]
  unfold eventMass fineSlotMass scoreMass
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (Fin W)))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, (P c).lookaheadFine_branch, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]
  by_cases hx : test (ω,x) <;> simp [hx, div_eq_mul_inv, mul_comm]

abbrev RootPath (C Ω E A : Type) (T W : ℕ) := Fin T × C × (Σ _ : Ω, History E A W)

/-- Compute an analytical witness for each slot conditional on the original
    coarse path and its prefix. Future coarse states are never modified. -/
def fineConditional (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (z : RootPath C Ω E A T W) (j : Fin W) (x : Option X) : ℝ :=
  let c := z.2.1
  let ω := z.2.2.1
  let ρ := (P c).root.branch ω (Q.block z.1 c)
  normalizeMass (fineFiber (P c) (fine c) forget ω j.val ρ
    (atPrefixRecord W j z.2.2.2)) none x

omit [NeZero W] in
theorem fineConditional_total (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (z : RootPath C Ω E A T W) (j : Fin W) :
    (∑ x, fineConditional Q P fine forget z j x) = 1 :=
  normalizeMass_total _ _

omit [NeZero W] in
theorem fineConditional_nonneg (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (z : RootPath C Ω E A T W) (j : Fin W) (x : Option X) :
    0 ≤ fineConditional Q P fine forget z j x :=
  normalizeMass_nonneg (fineFiber_nonneg _ _ _ _ _
    ((P z.2.1).root.branch_pos z.2.2.1 (Q.block_pos z.1 z.2.1)) _) _ _

def decoratedWeight (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (z : RootPath C Ω E A T W × (Fin W → Option X)) : ℝ :=
  WitnessDecoration.weight (liveWeight Q (fun c => (P c).virtual W))
    (fineConditional Q P fine forget) z

omit [NeZero W] in
theorem decorated_coarse (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (z : RootPath C Ω E A T W) :
    (∑ x : Fin W → Option X, decoratedWeight Q P fine forget (z,x)) =
      liveWeight Q (fun c => (P c).virtual W) z :=
  WitnessDecoration.coarse _ _ (fineConditional_total Q P fine forget) z

/-- The terminal test on a decorated virtual history is the fresh lookahead test
    at the original source checkpoint. Both uniform selections are averaged once. -/
theorem decoratedStop_eq_fresh (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (refines : ∀ c, RefinesTrial (r := r) (P c) (fine c) forget)
    (test : C → Ω × Option X → Prop) :
    uniformStopMass (decoratedWeight (W := W) Q P fine forget)
      (fun z j => test z.1.2.1 (z.1.2.2.1,z.2 j)) =
      (∑ t : Fin T, ∑ c, eventMass (fineProbe (W := W) P fine c) (Q.block t c) (test c)) / (T : ℝ) := by
  classical
  unfold decoratedWeight
  rw [WitnessDecoration.stopped _ _ (fineConditional_total Q P fine forget)
    (fun z _ x => test z.2.1 (z.2.2.1,x))]
  let mass (j : Fin W) (t : Fin T) (c : C) := fineSlotMass (P c) (fine c) j.val (Q.block t c) (test c)
  have fixedSlot (j : Fin W) :
      (∑ z : RootPath C Ω E A T W, liveWeight Q (fun c => (P c).virtual W) z *
        ∑ x, if test z.2.1 (z.2.2.1,x) then fineConditional Q P fine forget z j x else 0) =
        (∑ t, ∑ c, mass j t c) / (T : ℝ) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
    dsimp only [mass, fineSlotMass]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    let ρ := (P c).root.branch ω (Q.block t c)
    have slot := fine_slot_score (P c) (fine c) forget (refines c) ω W j ρ
      ((P c).root.branch_pos ω (Q.block_pos t c)) (fun x => if test c (ω,x) then 1 else 0)
    rw [← slot, scoreMass, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [liveWeight, (P c).virtual_branch, fineConditional]
    rw [div_mul_eq_mul_div]
    simp only [mul_ite, mul_one, mul_zero, ρ]
  calc
    _ = ((∑ j, ∑ t, ∑ c, mass j t c) / (T : ℝ)) / (W : ℝ) := by
      simp only [fixedSlot, Finset.sum_div]
    _ = ((∑ t, ∑ c, ∑ j, mass j t c) / (W : ℝ)) / (T : ℝ) := by
      rw [div_div, div_div, mul_comm (T : ℝ)]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by simp only [fineProbe_eventMass, mass, Finset.sum_div]

abbrev DecoratedRootPath (C Ω E A X : Type) (T W : ℕ) :=
  RootPath C Ω E A T W × (Fin W → Option X)

/-- A statistic that reads only the coarse history has the same mean before
    and after attaching the analytical witnesses. -/
theorem decorated_mean_coarse (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (W : ℕ) (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (g : RootPath C Ω E A T W → ℝ) :
    (∑ z : DecoratedRootPath C Ω E A X T W, decoratedWeight Q P fine forget z * g z.1) =
      ∑ x, liveWeight Q (fun c => (P c).virtual W) x * g x := by
  conv_lhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y : Fin W → Option X, decoratedWeight Q P fine forget (x,y) * g x) = _
  rw [← Finset.sum_mul, decorated_coarse]

def rootTrial (z : DecoratedRootPath C Ω E A X T W) (j : Fin W) : Option A :=
  (History.record W z.1.2.2.2 j).2

def rootHeavy {B : Type} {sites : ℕ} (D : LeafTest C B sites)
    (decode : Ω × Option X → Option B) (z : DecoratedRootPath C Ω E A X T W) (j : Fin W) :
    Finset (Fin sites) :=
  D.heavySites decode (z.1.2.2.1,z.2 j)

def rootListed {B : Type} {sites : ℕ} (D : LeafTest C B sites)
    (decode : Ω × Option X → Option B) (z : DecoratedRootPath C Ω E A X T W) (j : Fin W) :
    Finset (Fin sites) :=
  D.listedSites decode z.1.2.1 (z.1.2.2.1,z.2 j)

/-- The live trial is the recorded coarse string. Its heavy/listed predicates are
    read from the analytical witness and the original saved source list. -/
theorem decorated_source_marginals_le {B : Type} {sites : ℕ} (Q : Checkpoints C T d r)
    (P : C → Plan Ω E A d) (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (refines : ∀ c, RefinesTrial (r := r) (P c) (fine c) forget)
    (D : LeafTest C B sites) (decode : Ω × Option X → Option B) :
    (∑ i, uniformStopMass (decoratedWeight (W := W) Q P fine forget) (fun z j =>
      rootTrial z j ≠ none ∧ i ∈ rootHeavy D decode z j ∧ i ∉ rootListed D decode z j)) ≤
      (∑ t : Fin T, freshMissAt Q D decode (fineProbe (W := W) P fine) t) / (T : ℝ) := by
  classical
  have nonneg (z : DecoratedRootPath C Ω E A X T W) :
      0 ≤ decoratedWeight Q P fine forget z :=
    mul_nonneg (liveWeight_nonneg Q (fun c => (P c).virtual W) z.1)
      (Finset.prod_nonneg fun j _ => fineConditional_nonneg Q P fine forget z.1 j (z.2 j))
  have event (i : Fin sites) (z : DecoratedRootPath C Ω E A X T W) (j : Fin W)
      (h : rootTrial z j ≠ none ∧ i ∈ rootHeavy D decode z j ∧ i ∉ rootListed D decode z j) :
      D.miss decode z.1.2.1 i (z.1.2.2.1,z.2 j) := by
    obtain ⟨_, hh, hl⟩ := h
    cases hd : decode (z.1.2.2.1,z.2 j) with
    | none => simp [rootHeavy, LeafTest.heavySites, hd] at hh
    | some x =>
      exact ⟨x, hd, by simpa [rootHeavy, LeafTest.heavySites, hd] using hh,
        by simpa [rootListed, LeafTest.listedSites, hd] using hl⟩
  calc
    _ ≤ ∑ i, uniformStopMass (decoratedWeight (W := W) Q P fine forget) (fun z j =>
      D.miss decode z.1.2.1 i (z.1.2.2.1,z.2 j)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold uniformStopMass
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg W)
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro z _
      by_cases h : rootTrial z j ≠ none ∧ i ∈ rootHeavy D decode z j ∧ i ∉ rootListed D decode z j
      · simp [h, event i z j h]
      · simp only [h, ite_false]
        split <;> simp [nonneg]
    _ = _ := by
      have test (i : Fin sites) := decoratedStop_eq_fresh (W := W) Q P fine forget refines
        (fun c => D.miss decode c i)
      simp_rw [test, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem decorated_sourceMarginals {B : Type} {leafSample trials pair : ℝ}
    (S : SourceRecordingAt leafSample trials pair) (Q : Checkpoints C S.slots d r)
    (P : C → Plan Ω E A d) (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (refines : ∀ c, RefinesTrial (r := r) (P c) (fine c) forget)
    (D : LeafTest C B S.sources) (decode : Ω × Option X → Option B)
    (fresh_source : ∀ t, S.heavyMiss t = freshMissAt Q D decode (fineProbe (W := W) P fine) t) :
    (∑ i, uniformStopMass (decoratedWeight (W := W) Q P fine forget) (fun z j =>
      rootTrial z j ≠ none ∧ i ∈ rootHeavy D decode z j ∧ i ∉ rootListed D decode z j)) ≤
      S.leafMiss := by
  rw [S.stopLaw]
  simp_rw [fresh_source]
  exact decorated_source_marginals_le (W := W) Q P fine forget refines D decode

/-- Assemble leaf coverage for the real coarse root trial. The raw-cut theorem
    supplies insufficient heavy coverage and the fresh source trial supplies misses. -/
def leafOpeningCover {B : Type} {leafSample trials pair c finiteErr : ℝ} {m k q : ℕ}
    (S : SourceRecordingAt leafSample trials pair) (Q : Checkpoints C S.slots d r)
    (P : C → Plan Ω E A d) (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    (refines : ∀ c, RefinesTrial (r := r) (P c) (fine c) forget)
    (D : LeafTest C B S.sources) (decode : Ω × Option X → Option B)
    (fresh_source : ∀ t, S.heavyMiss t = freshMissAt Q D decode (fineProbe (W := W) P fine) t)
    (tree : DecoratedRootPath C Ω E A X S.slots W → ThresholdTree (Fin S.sources))
    (candidates : DecoratedRootPath C Ω E A X S.slots W → Finset A)
    (cut : SecondPhaseRawCut.StoppedCut m k c q (decoratedWeight Q P fine forget)
      rootTrial tree (rootHeavy D decode))
    (hc : 0 ≤ c) (budget : SecondPhaseRawCut.rootRate m k c q ≤ finiteErr)
    (accepted : ∀ z, 0 < decoratedWeight Q P fine forget z → ∀ j a,
      rootTrial z j = some a → ∃ t : OpenedTree (Fin S.sources) A,
      t.value = a ∧ t.shape = tree z ∧ t.valid ∧ t.marked (rootListed D decode z j) ∧
      ∀ a', t.allows a' ↔ a' ∈ candidates z) :
    LeafOpeningCover S.sources (decoratedWeight Q P fine forget) candidates rootTrial S.leafMiss finiteErr :=
  cut.toLeafOpeningCover hc (Nat.pos_of_ne_zero (NeZero.ne W)) (rootListed D decode) accepted budget
    (decorated_sourceMarginals S Q P fine forget refines D decode fresh_source)

end VirtualRoot

section SourceKernel

open SourceStopExecution

variable {State Outcome : Type} [Fintype Outcome] {T padded sites : ℕ}

abbrev SourcePath (Outcome : Type) (T padded : ℕ) := (Fin T → Fin padded) × (Fin T → Outcome)

omit [Fintype Outcome] in
private theorem checkpoint_eq_replay (K : Kernel State Outcome padded) (start : State)
    (tape : Fin T → Fin padded) (t : Fin T) :
    K.checkpoint start T tape t = (K.run start T tape).map (fun out => K.before start tape out t) := by
  have constant (s : State) : ((K.draw s (tape t)).map (s, ·)).map Prod.fst = PMF.pure s := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  have h := congrArg (fun μ : PMF (State × Outcome) => μ.map Prod.fst)
    (K.checkpoint_marginal start tape t)
  simpa only [PMF.map_bind, constant, PMF.bind_pure, PMF.map_comp, Function.comp_def] using h.symm

/-- The same actual source selection tape and local outcomes produce the
    checkpoint law and its weighted full-path replay. -/
theorem source_heavyMiss_weighted (K : Kernel State Outcome padded) (start : State)
    (miss : State → Fin sites → PMF Bool) (t : Fin T) :
    K.heavyMiss start miss t = ∑ x : SourcePath Outcome T padded,
      K.pathWeight start x * ∑ i, (miss (K.before start x.1 x.2 t) i true).toReal := by
  classical
  have expect (i : Fin sites) (tape : Fin T → Fin padded) :
      K.checkpointTest start (fun s => miss s i) tape t = ∑ out : Fin T → Outcome,
        (K.run start T tape out).toReal * (miss (K.before start tape out t) i true).toReal := by
    rw [Kernel.checkpointTest, checkpoint_eq_replay K start tape t, PMF.bind_map, PMF.bind_apply,
      tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun out _ => ENNReal.toReal_mul
    · intro out _
      exact ENNReal.mul_ne_top ((K.run start T tape).apply_ne_top out)
        ((miss (K.before start tape out t) i).apply_ne_top true)
  simp only [Kernel.heavyMiss, expect, Fintype.sum_prod_type, Finset.sum_div, Kernel.pathWeight,
    div_mul_eq_mul_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tape _
  rw [Finset.sum_comm]

/-- Keep the entire finite source history, including the saved slot itself,
    but use only its actual prefix state in the continuation. -/
def sourceCheckpoints (K : Kernel State Outcome padded) (start : State)
    (state : State → JointOperator d r) (hstate : ∀ s, (state s).PosSemidef) :
    Checkpoints (Fin T × SourcePath Outcome T padded) T d r :=
  Checkpoints.ofWeighted (fun t c => if c.1 = t then K.pathWeight start c.2 else 0)
    (fun t c => by split; exact K.pathWeight_nonneg start c.2; exact le_rfl)
    (fun _ c => state (K.before start c.2.1 c.2.2 c.1)) (fun _ _ => hstate _)

/-- Convert terminal readout agreement on positive-weight source checkpoints to
    the full original source statistic. Zero-weight paths contribute zero. -/
theorem freshMissAt_ofSource {Y O : Type} [Fintype O] (K : Kernel State Outcome padded)
    (start : State) (state : State → JointOperator d r) (hstate : ∀ s, (state s).PosSemidef)
    (D : LeafTest (Fin T × SourcePath Outcome T padded) Y sites) (decode : O → Option Y)
    (probe : (Fin T × SourcePath Outcome T padded) → Instrument O d)
    (miss : State → Fin sites → PMF Bool)
    (terminal : ∀ (t : Fin T) (x : SourcePath Outcome T padded) i,
      0 < K.pathWeight start x →
      let s := K.before start x.1 x.2 t
      eventMass (probe (t,x)) (state s) (D.miss decode (t,x) i) = (miss s i true).toReal)
    (t : Fin T) :
    freshMissAt (sourceCheckpoints K start state hstate) D decode probe t = K.heavyMiss start miss t := by
  classical
  rw [sourceCheckpoints, freshMissAt_ofWeighted, source_heavyMiss_weighted]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp only [ite_true]
    apply Finset.sum_congr rfl
    intro x _
    rcases (K.pathWeight_nonneg start x).eq_or_lt with hz | hp
    · simp [← hz]
    · apply congrArg (fun value : ℝ => K.pathWeight start x * value)
      exact Finset.sum_congr rfl (fun i _ => terminal t x i hp)
  · intro u _ hu
    simp [hu]
  · simp

end SourceKernel

section NativeSource

open SourceStopExecution SourceStopExecution.Recorder

variable {sites padded sdim estimates seeds indices fingerprints : ℕ} {Image : Type}
variable [Nonempty (Fin seeds)]

abbrev SourceOutcome (estimates seeds indices fingerprints : ℕ) :=
  SourceStopExecution.Recorder.Outcome estimates seeds indices fingerprints

abbrev SourceMemory (padded sdim estimates seeds indices fingerprints : ℕ) :=
  Memory sdim × Kernel.Log (padded := padded) (Outcome := SourceOutcome estimates seeds indices fingerprints)

abbrev SourceLabel (T padded estimates seeds indices fingerprints : ℕ) :=
  Fin T × SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded

private def singletonRecord (previous : Option ℕ) : Finset ℕ :=
  previous.elim ∅ fun j => {j}

@[simp] private theorem missing_singletonRecord (previous : Option ℕ) (u : ℕ) :
    u ∉ singletonRecord previous ↔ some u ≠ previous := by
  cases previous <;> simp [singletonRecord]

variable (R : Operations sites padded sdim estimates seeds indices fingerprints Image)
  (s : Memory sdim) {T : ℕ}

/-- Save exactly the first positive index in the actual source log. -/
def recordedLeafTest : LeafTest (SourceLabel T padded estimates seeds indices fingerprints) (Fin sdim) sites where
  saved c i := singletonRecord (R.kernel.savedLog
    (R.kernel.logged.before (s,[]) c.2.1 c.2.2 c.1).2 i)
  heavy x i := R.image i x ∈ R.heavy i (R.index i x)
  index x i := (R.index i x).val

def decodeRecorded {O : Type} (represent : O → Option (Fin sdim)) (o : O) : Option (Fin sdim) :=
  (represent o).filter R.accepted

theorem recordedLeafTest_miss {O : Type} (represent : O → Option (Fin sdim))
    (c : SourceLabel T padded estimates seeds indices fingerprints) (i : Fin sites) (o : O) :
    (recordedLeafTest (T := T) R s).miss (decodeRecorded R represent) c i o ↔
      R.missed i (R.kernel.savedLog (R.kernel.logged.before (s,[]) c.2.1 c.2.2 c.1).2 i) (represent o) := by
  cases ho : represent o with
  | none => simp [LeafTest.miss, decodeRecorded, ho, Operations.missed]
  | some a =>
    cases ha : R.accepted a <;>
      simp [LeafTest.miss, decodeRecorded, ho, ha, Operations.missed, recordedLeafTest]

/-- A backend checks its fresh terminal event at each positive-weight checkpoint. The
    saved list and the source stopping weights come from the source programs. -/
theorem freshMissAt_recorded {O : Type} [Fintype O] (represent : O → Option (Fin sdim))
    (state : SourceMemory padded sdim estimates seeds indices fingerprints → JointOperator d r)
    (hstate : ∀ p, (state p).PosSemidef)
    (probe : SourceLabel T padded estimates seeds indices fingerprints → Instrument O d)
    (terminal_check : ∀ (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded)
        (i : Fin sites),
      0 < R.kernel.logged.pathWeight (s,[]) x →
      let p := R.kernel.logged.before (s,[]) x.1 x.2 t
      eventMass (probe (t,x)) (state p) ((recordedLeafTest R s).miss (decodeRecorded R represent) (t,x) i) =
        eventProb (R.fresh p.1) (R.missed i (R.kernel.savedLog p.2 i)))
    (t : Fin T) :
    freshMissAt (sourceCheckpoints R.kernel.logged (s,[]) state hstate) (recordedLeafTest R s)
      (decodeRecorded R represent) probe t = R.heavyAt s t := by
  apply freshMissAt_ofSource R.kernel.logged (s,[]) state hstate _ _ probe R.missProgram _ t
  intro j x i hp
  let p := R.kernel.logged.before (s,[]) x.1 x.2 j
  change eventMass (probe (j,x)) (state p) _ = (R.missProgram p i true).toReal
  rw [Operations.missProgram, ← eventProb_apply]
  simpa only [decide_eq_true_eq] using terminal_check j x i hp

open RecorderInstrument

/-- `LeafOpeningCover.sourceMarginals` for the concrete source recorder, with the
    heavy-miss budget of its actual fresh terminal experiment. -/
theorem recorded_sourceMarginals {Ω E A X : Type} [Fintype Ω] [Fintype E] [Fintype A] [Fintype X]
    {W : ℕ} [NeZero W] (slots : 0 < T) (padding : 0 < padded) (pad : sites ≤ padded)
    (state : SourceMemory padded sdim estimates seeds indices fingerprints → JointOperator d r)
    (hstate : ∀ p, (state p).PosSemidef)
    (P : SourceLabel T padded estimates seeds indices fingerprints → Plan Ω E A d)
    (fine : SourceLabel T padded estimates seeds indices fingerprints → Ω → Instrument (Option X) d)
    (forget : Option X → Option A) (refines : ∀ c, RefinesTrial (r := r) (P c) (fine c) forget)
    (represent : Ω × Option X → Option (Fin sdim))
    (terminal_check : ∀ (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded)
        (i : Fin sites),
      0 < R.kernel.logged.pathWeight (s,[]) x →
      let p := R.kernel.logged.before (s,[]) x.1 x.2 t
      eventMass (fineProbe (W := W) P fine (t,x)) (state p)
        ((recordedLeafTest R s).miss (decodeRecorded R represent) (t,x) i) =
        eventProb (R.fresh p.1) (R.missed i (R.kernel.savedLog p.2 i))) :
    let Q := sourceCheckpoints R.kernel.logged (s,[]) state hstate
    let D := recordedLeafTest R s
    let decode := decodeRecorded R represent
    (∑ i, uniformStopMass (decoratedWeight (W := W) Q P fine forget) (fun z j =>
      rootTrial z j ≠ none ∧ i ∈ rootHeavy D decode z j ∧ i ∉ rootListed D decode z j)) ≤
      (R.sourceRecording s T slots padding pad).leafMiss :=
  decorated_sourceMarginals (R.sourceRecording s T slots padding pad) _ P fine forget refines _ _
    (fun t => (freshMissAt_recorded R s represent state hstate
      (fineProbe (W := W) P fine) terminal_check t).symm)

end NativeSource

end
end OwfCommit.RecorderMarginals
